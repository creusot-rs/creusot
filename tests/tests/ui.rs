use clap::Parser;
use libc::{STDOUT_FILENO, TIOCGWINSZ, c_ushort, ioctl};
use regex::Regex;
use serde_json;
use std::{
    env,
    fs::{self, File},
    io::{self, BufRead, BufReader, IsTerminal, Write},
    path::{Path, PathBuf},
    process::{Command, ExitCode, Output},
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering::SeqCst},
    },
    thread,
};
use termcolor::{Buffer, BufferWriter, Color, ColorChoice, ColorSpec, StandardStream, WriteColor};

mod diff;
use diff::differ;

macro_rules! writeln_color {
    ($out:expr, $color:expr, $($arg:tt)*) => {
        $out.set_color(ColorSpec::new().set_fg(Some($color))).unwrap();
        writeln!($out, $($arg)*).unwrap();
        $out.reset().unwrap();
    };
}

/// Used to query the size of the terminal
#[derive(Default)]
#[repr(C)]
struct TermSize {
    row: c_ushort,
    col: c_ushort,
    x: c_ushort,
    y: c_ushort,
}

#[derive(Debug, Parser)]
struct Args {
    /// Suppress all output other than failing test cases
    #[clap(long)]
    quiet: bool,
    /// Force color output
    #[clap(long)]
    force_color: bool,
    /// Overwrite expected output files with actual output
    #[clap(long)]
    bless: bool,
    #[clap(long)]
    with_spans: bool,
    /// Run #[erasure] checks on creusot-std (and only that)
    #[clap(long)]
    erasure_check: bool,
    /// Number of threads for rustc's parallel frontend (`-Zthreads`) in each test.
    /// With more than one thread, the order of diagnostics is nondeterministic.
    #[clap(long, default_value_t = 1)]
    threads: usize,
    /// Only run tests which contain one of these strings
    filter: Vec<String>,
}

impl Args {
    fn stream(&self) -> StandardStream {
        StandardStream::stdout(if self.force_color {
            ColorChoice::Always
        } else {
            ColorChoice::Never
        })
    }
}

fn main() -> ExitCode {
    let mut args = Args::parse();
    if env::var("CI").is_ok() {
        args.quiet = true;
        args.force_color = true;
    } else {
        args.force_color = args.force_color || std::io::stdout().is_terminal();
    }
    // Go to the root of the creusot repository.
    std::env::set_current_dir("..").unwrap();
    build_creusot_rustc(args.force_color);
    build_cargo_creusot(args.force_color);

    let base_path: &Path = env!("CARGO_MANIFEST_DIR").as_ref();
    let mut paths = CreusotPaths::new(base_path.parent().unwrap());

    if args.erasure_check {
        erasure_check(&paths);
        return ExitCode::SUCCESS;
    }

    let test_creusot_std =
        args.filter.is_empty() || args.filter.iter().any(|filter| filter == "creusot-std");
    let Some(creusot_std_success) = translate_creusot_std(&args, &mut paths, test_creusot_std)
    else {
        return ExitCode::FAILURE;
    };

    let mut total = if test_creusot_std { 1 } else { 0 };
    let (mut failed, mut blessed) = if creusot_std_success {
        (0, 0)
    } else if args.bless {
        (0, 1)
    } else {
        (1, 0)
    };

    let (fail1, blessed1, total1) =
        should_fail(&["tests/should_fail/**/*.rs"], &args, |p| run_creusot(p, &paths, &args));
    let (fail2, blessed2, total2) =
        should_succeed(&["examples/**/*.rs", "tests/should_succeed/**/*.rs"], &args, |p| {
            run_creusot(p, &paths, &args)
        });

    total += total1 + total2;
    blessed += blessed1 + blessed2;
    failed += fail1 + fail2;
    if failed > 0 {
        let mut out = args.stream();
        writeln_color!(out, Color::Red, "{failed} failures out of {total} tests");
        return ExitCode::FAILURE;
    } else if blessed > 0 {
        let mut out = args.stream();
        writeln_color!(out, Color::Blue, "{blessed} blessed out of {total} tests");
    }

    println!("All tests passed!");
    ExitCode::SUCCESS
}

const CARGO_CREUSOT: &str = "target/debug/cargo-creusot";
const CREUSOT_RUSTC: &str = "target/debug/creusot-rustc";

fn build_creusot_rustc(force_color: bool) {
    cargo_build("creusot-rustc", force_color)
}

fn build_cargo_creusot(force_color: bool) {
    cargo_build("cargo-creusot", force_color)
}

fn cargo_build(target: &str, force_color: bool) {
    println!("Building {target}...");
    let mut cargo = Command::new("cargo");
    cargo.args(["build", "--bin", target]);
    if force_color {
        cargo.args(["--color", "always"]);
    }
    // Inherit stdout/stderr so that warnings and progress are shown, not just errors.
    if !cargo.status().unwrap().success() {
        std::process::exit(1)
    }
}

struct CreusotPaths {
    creusot_rustc: PathBuf,
    rmeta: PathBuf,
    cmeta: PathBuf,
    libs: Vec<PathBuf>,
}

impl CreusotPaths {
    fn new(base: &Path) -> Self {
        let creusot = base.join("target/creusot/debug");
        Self {
            creusot_rustc: base.join(CREUSOT_RUSTC),
            // Dummy to be set by translate_creusot_std
            rmeta: PathBuf::new(),
            cmeta: creusot.join("libcreusot_std.cmeta"),
            libs: vec![],
        }
    }
}

const CREUSOT_STD_ACTUAL: &'static str = "tests/creusot-std.actual";
const CREUSOT_STD: &'static str = "tests/creusot-std";

/// Run cargo creusot on creusot-std
///
/// - Output translation to `CREUSOT_STD_ACTUAL`, to be compared with `CREUSOT_STD`.
/// - Record compiled artifacts in `paths` (for invoking creusot-rustc ourselves, without cargo).
/// - Return `None` if the translation failed
/// - Return `Some(false)` if `test_creusot_std` is true and the translation succeeded
///   but changed or produced warnings.
fn translate_creusot_std(
    args: &Args,
    paths: &mut CreusotPaths,
    test_creusot_std: bool,
) -> Option<bool> {
    print!("Translating creusot-std... ");
    std::io::stdout().flush().unwrap();
    if test_creusot_std {
        std::process::Command::new("touch").args(["creusot-std/src/lib.rs"]).status().unwrap();
    }

    let mut out = args.stream();
    let _ = std::fs::remove_dir_all(CREUSOT_STD_ACTUAL); // Remove if it exists
    let output =
        build_creusot_std(paths, test_creusot_std, true, ErasureCheck::No, args.with_spans)
            .expect("could not translate `creusot_std`");
    if !output.status.success() {
        writeln_color!(out, Color::Red, "could not translate");
        out.flush().unwrap();
        eprintln!("{}", String::from_utf8(output.stderr).unwrap());
        return None;
    }

    use serde_json::Value;
    for line in output.stdout.lines() {
        let line: Value = serde_json::from_str(&line.unwrap()).unwrap();
        let Some(object) = line.as_object() else {
            continue;
        };
        let Some(filenames) = object.get("filenames") else {
            continue;
        };
        let Some(filename) = filenames
            .as_array()
            .iter()
            .flat_map(|array| array.iter())
            .filter_map(|name| {
                name.as_str().and_then(|name| {
                    if name.ends_with(".rmeta") || name.ends_with(".so") || name.ends_with(".dylib")
                    {
                        Some(name)
                    } else {
                        None
                    }
                })
            })
            .next()
        else {
            continue;
        };
        let mut path = PathBuf::from(filename);
        if filename.contains("libcreusot_std-") {
            paths.rmeta = path.clone();
        }
        path.pop();
        paths.libs.push(path);
    }

    if !test_creusot_std {
        println!();
        return Some(true);
    };

    let has_stderr = !output.stderr.is_empty();

    // Warnings in creusot-std will be counted as an error at the end,
    // but we still allow --bless so we can experiment without resolving warnings immediately.
    if has_stderr {
        writeln_color!(out, Color::Yellow, "warnings");
        out.flush().unwrap();
        eprintln!("{}", std::str::from_utf8(&output.stderr).unwrap());
    }

    let diff = diff_creusot_std(args.force_color);
    let unchanged = diff.len() == 0;

    if args.bless {
        if unchanged {
            writeln_color!(out, Color::Green, "unchanged");
        } else {
            writeln_color!(out, Color::Blue, "blessed");
            promote_creusot_std();
        }
    } else {
        if unchanged {
            writeln_color!(out, Color::Green, "ok");
        } else {
            writeln_color!(out, Color::Red, "failure");
        };

        const MAX_CHARS: usize = 3000;
        if diff.len() < MAX_CHARS {
            out.write(diff.as_slice()).unwrap();
        } else {
            out.write(&diff.as_slice()[..MAX_CHARS]).unwrap();
            writeln!(out).unwrap();
            writeln_color!(out, Color::Magenta, "... (output truncated)");
        }
        out.flush().unwrap();
    }

    Some(unchanged && !has_stderr)
}

/// Compare Coma files in directories `creusot-std.actual` and `creusot-std`
fn diff_creusot_std(color: bool) -> Buffer {
    // glob produces paths in alphabetical order, so we can compare them in one pass.
    let mut actual = glob::glob(&format!("{CREUSOT_STD_ACTUAL}/**/*.coma"))
        .unwrap()
        .map(|path| path.unwrap().strip_prefix(CREUSOT_STD_ACTUAL).unwrap().to_path_buf());
    let mut expected = glob::glob(&format!("{CREUSOT_STD}/**/*.coma"))
        .unwrap()
        .map(|path| path.unwrap().strip_prefix(CREUSOT_STD).unwrap().to_path_buf());
    let mut cur_actual = actual.next();
    let mut cur_expected = expected.next();
    let mut actual_only = vec![];
    let mut expected_only = vec![];
    let mut to_diff = vec![];
    use std::cmp::Ordering::*;
    loop {
        match (&cur_actual, &cur_expected) {
            (Some(actual_file), Some(expected_file)) => match actual_file.cmp(expected_file) {
                Less => {
                    actual_only.push(actual_file.clone());
                    cur_actual = actual.next();
                }
                Greater => {
                    expected_only.push(expected_file.clone());
                    cur_expected = expected.next();
                }
                Equal => {
                    to_diff.push(actual_file.clone());
                    cur_actual = actual.next();
                    cur_expected = expected.next();
                }
            },
            (None, Some(expected_file)) => {
                expected_only.push(expected_file.clone());
                expected_only.extend(expected);
                break;
            }
            (Some(actual_file), None) => {
                actual_only.push(actual_file.clone());
                actual_only.extend(actual);
                break;
            }
            (None, None) => break,
        }
    }
    let mut out = if color { Buffer::ansi() } else { Buffer::no_color() };
    if !actual_only.is_empty() {
        writeln_color!(out, Color::Red, "Only in {CREUSOT_STD_ACTUAL}: {actual_only:?}");
    }
    if !expected_only.is_empty() {
        writeln_color!(out, Color::Red, "Only in {CREUSOT_STD}: {expected_only:?}");
    }
    for file in to_diff {
        diff::differ_simple(
            &mut out,
            &PathBuf::from(CREUSOT_STD_ACTUAL).join(&file),
            &PathBuf::from(CREUSOT_STD).join(&file),
        );
    }
    out
}

/// Move Coma files from `creusot-std.actual` to `creusot-std`.
fn promote_creusot_std() {
    // First remove the existing Coma files in case some no longer exist in the new output.
    for file in glob::glob(&format!("{}/**/*.coma", CREUSOT_STD)).unwrap() {
        std::fs::remove_file(file.unwrap()).unwrap();
    }
    for source in glob::glob(&format!("{}/**/*.coma", CREUSOT_STD_ACTUAL)).unwrap() {
        let source = source.unwrap();
        let mut target = PathBuf::from(CREUSOT_STD);
        target.push(source.strip_prefix(CREUSOT_STD_ACTUAL).unwrap());
        std::fs::create_dir_all(target.parent().unwrap()).unwrap();
        std::fs::rename(source, target).unwrap();
    }
}

enum ErasureCheck {
    No,
    Warn,
    Error,
}

fn build_creusot_std(
    paths: &CreusotPaths,
    output_coma: bool,
    output_cmeta: bool,
    erasure_check: ErasureCheck,
    with_spans: bool,
) -> Result<Output, io::Error> {
    let mut build = Command::new(CARGO_CREUSOT);
    build.arg("creusot"); // cargo creusot
    build.arg(match erasure_check {
        ErasureCheck::No => "--erasure-check=no",
        ErasureCheck::Warn => "--erasure-check=warn",
        ErasureCheck::Error => "--erasure-check=error",
    });
    if output_coma {
        build.args(["--output-dir", CREUSOT_STD_ACTUAL]);
    } else {
        build.arg("--no-output");
    }
    if output_cmeta {
        build.args(["--creusot-extern", &format!("creusot_std={}", paths.cmeta.display())]);
    } else {
        build.arg("--export-metadata=false");
    }
    if with_spans {
        build.arg("--span-mode=absolute");
    } else {
        build.arg("--span-mode=off");
    }
    build.args(["--only=coma", "--package", "creusot-std", "--no-check-version"]);
    build.arg("--creusot-rustc").arg(&paths.creusot_rustc);
    build
        .args([
            "--",
            "--package",
            "creusot-std",
            "--quiet",
            "-Fsc-drf",
            "--message-format=json-render-diagnostics,json-diagnostic-rendered-ansi",
            "--color=always",
        ])
        .env("CREUSOT_CONTINUE", "true");
    if matches!(erasure_check, ErasureCheck::Warn | ErasureCheck::Error) {
        build.arg("-Zbuild-std=core,std");
    }
    build.output()
}

fn run_creusot(file: &Path, paths: &CreusotPaths, args: &Args) -> Option<std::process::Command> {
    // Magic comment with instructions for creusot
    let header_line = BufReader::new(File::open(file).unwrap()).lines().next().unwrap().unwrap();
    if header_line.contains("UISKIP") {
        return None;
    }

    let mut cmd = Command::new(&paths.creusot_rustc);
    cmd.current_dir(file.parent().unwrap());

    // Find comment chunks of the form CREUSOT_ARG=ARGUMENT. Does not support spaces in arguments currently (would require real parser)
    let header_args: Vec<_> = header_line
        .split(" ")
        .filter_map(|chunk| {
            let (first, rest) = chunk.split_once("=")?;
            if first != "CREUSOT_ARG" { None } else { Some(rest) }
        })
        .collect();

    cmd.args(["--diagnostic-width=100", "-Zwrite-long-types-to-disk=no"]);
    cmd.args(["--edition=2024", "-Zno-codegen"]);
    // `CRATE_TYPE=bin` in the header compiles the test as a binary (e.g., to have a `main`).
    let crate_type =
        header_line.split(" ").find_map(|chunk| chunk.strip_prefix("CRATE_TYPE=")).unwrap_or("lib");
    cmd.arg(format!("--crate-type={crate_type}"));
    cmd.args(["--extern", &format!("creusot_std={}", paths.rmeta.display())]);
    cmd.arg(format!("-Zthreads={}", args.threads));
    cmd.arg(file.file_name().unwrap());

    for path in paths.libs.iter() {
        cmd.arg("-L").arg(format!("dependency={}", path.display()));
    }

    if header_line.contains("SHORT_ERROR") {
        cmd.arg("--error-format=short");
    }

    let rec_limit_re = Regex::new(r"RECURSION_LIMIT ((\d|\.)+)").unwrap();
    let rec_limit = rec_limit_re.captures_iter(&header_line).next().map(|c| c[1].to_owned());
    if let Some(rec_limit) = rec_limit {
        cmd.arg(format!("-Zmin-recursion-limit={}", rec_limit));
    }

    cmd.arg("--");

    if header_line.contains("COMASKIP") {
        cmd.arg("--no-output");
    } else {
        cmd.arg("--stdout");
    }

    cmd.args([
        "--export-metadata=false",
        // we will write the coma output next to the .rs file
        "--spans-relative-to=.",
    ]);

    if !header_args.iter().any(|arg| arg.starts_with("--span-mode")) {
        if args.with_spans {
            cmd.arg("--span-mode=relative");
        } else {
            cmd.arg("--span-mode=off");
        }
    }
    cmd.args(header_args);
    cmd.args(["--creusot-extern", &format!("creusot_std={}", paths.cmeta.display())]);

    Some(cmd)
}

fn should_succeed<B>(s: &[&str], args: &Args, b: B) -> (usize, usize, usize)
where
    B: Fn(&Path) -> Option<std::process::Command> + Send + Sync,
{
    glob_runner(s, args, b, true)
}

fn should_fail<B>(s: &[&str], args: &Args, b: B) -> (usize, usize, usize)
where
    B: Fn(&Path) -> Option<std::process::Command> + Send + Sync,
{
    glob_runner(s, args, b, false)
}

/// Replace global paths in `s` with ".", provided `s` is in fact a string.
fn erase_global_paths(s: &mut Vec<u8>) {
    let base_path: &Path = env!("CARGO_MANIFEST_DIR").as_ref();
    let base_path = base_path.parent().unwrap().display().to_string();

    let Ok(err) = std::str::from_utf8(s) else { return };
    if err.contains(&base_path) {
        let new_stderr = err.replacen(&base_path, ".", usize::MAX);
        *s = new_stderr.into();
    }
}

/// Returns `(tests failed, total tests)`
fn glob_runner<B>(
    pats: &[&str],
    args: &Args,
    command_builder: B,
    should_succeed: bool,
) -> (usize, usize, usize)
where
    B: Fn(&Path) -> Option<std::process::Command> + Send + Sync,
{
    let out = args.stream();
    let test_failures = AtomicUsize::new(0);
    let test_blessed = AtomicUsize::new(0);
    let test_count = AtomicUsize::new(0);

    let entries = Mutex::new(pats.into_iter().flat_map(|s| glob::glob(s).unwrap()));
    let nb_threads = thread::available_parallelism().map(|n| n.into()).unwrap_or(1usize);
    let out = Mutex::new((Vec::new(), out));

    // Print all test currently running
    let write_in_flight = |in_flight: &Vec<String>, out: &mut StandardStream| {
        // get terminal width
        let mut size: TermSize = TermSize::default();
        unsafe { ioctl(STDOUT_FILENO, TIOCGWINSZ.into(), &mut size as *mut _) };
        let width = size.col as usize;
        // Save cursor position
        write!(out, "\x1b7").unwrap();
        let mut wrote = 0;
        write!(out, "Testing: ").unwrap();
        wrote += "Testing: ".len();
        for (i, name) in in_flight.iter().enumerate() {
            if i != 0 {
                write!(out, ", ").unwrap();
                wrote += ", ".len();
            }
            if wrote + name.len() + 5 > width {
                // Do not overflow the line, or output breaks!
                write!(out, "...").unwrap();
                break;
            }
            write!(out, "{name}").unwrap();
            wrote += name.len();
        }
        // restore cursor position (put it back at the beginning of the line)
        write!(out, "\x1b8").unwrap();
        out.flush().unwrap();
    };
    // erase after the cursor to the end of the screen
    let erase_in_flight = |out: &mut StandardStream| write!(out, "\x1b[J").unwrap();

    thread::scope(|s| {
        let worker = || {
            // invariant: the cursor is always at the start of the line where we should write `Testing ...`
            loop {
                let Some(entry) = entries.lock().unwrap().next() else {
                    return;
                };
                let entry = entry.unwrap();

                if !args.filter.is_empty()
                    && !args
                        .filter
                        .iter()
                        .any(|filter| entry.to_str().is_some_and(|entry| entry.contains(filter)))
                {
                    continue;
                }
                test_count.fetch_add(1, SeqCst);
                let entry_name = entry.file_stem().unwrap().to_str().unwrap();

                let output = match command_builder(&entry) {
                    None => continue,
                    Some(mut c) => {
                        if !args.quiet {
                            let mut out = out.lock().unwrap();
                            let (in_flight, out) = &mut *out;
                            in_flight.push(entry_name.to_string());
                            erase_in_flight(out);
                            write_in_flight(in_flight, out);
                        }
                        let mut o = c.output().unwrap();
                        // Replace global paths in stderr with (a simulacrum of) local paths
                        erase_global_paths(&mut o.stderr);
                        o
                    }
                };

                let stderr = entry.with_extension("stderr");
                let stdout = entry.with_extension("coma");

                let (success, buf) =
                    differ(&output, &stdout, &stderr, should_succeed, args.force_color).unwrap();

                let mut out = out.lock().unwrap();
                let (in_flight, out) = &mut *out;

                if !args.quiet
                    && let Some(i) = in_flight.iter().position(|n| n == entry_name)
                {
                    in_flight.remove(i);
                }

                if args.bless && !(should_succeed && !output.status.success()) {
                    if output.stdout.is_empty() {
                        let _ = std::fs::remove_file(stdout);
                    } else {
                        std::fs::write(stdout, &output.stdout).unwrap();
                    }

                    let no_warn = output.stderr.is_empty();
                    if no_warn {
                        let _ = std::fs::remove_file(stderr);
                    } else {
                        std::fs::write(stderr, &output.stderr).unwrap();
                    }

                    if !success {
                        erase_in_flight(out);
                        write!(out, "{}: ", entry.display()).unwrap();
                        if args.with_spans {
                            writeln_color!(out, Color::Blue, "blessed with spans");
                        } else if no_warn {
                            writeln_color!(out, Color::Blue, "blessed");
                        } else {
                            writeln_color!(out, Color::Magenta, "blessed (with warnings)");
                        }
                        test_blessed.fetch_add(1, SeqCst);
                    }
                } else {
                    if !success {
                        erase_in_flight(out);
                        write!(out, "{}: ", entry.display()).unwrap();
                        writeln_color!(out, Color::Red, "failure");
                        test_failures.fetch_add(1, SeqCst);
                    };
                    out.flush().unwrap();

                    let wrt = BufferWriter::stdout(ColorChoice::Always);
                    wrt.print(&buf).unwrap();
                }
                if !args.quiet {
                    erase_in_flight(out);
                    if !in_flight.is_empty() {
                        write_in_flight(in_flight, out);
                    }
                }
            }
        };
        let mut handles = Vec::new();
        for _ in 0..nb_threads {
            handles.push(s.spawn(worker));
        }
    });

    (test_failures.load(SeqCst), test_blessed.load(SeqCst), test_count.load(SeqCst))
}

/// This test runs on its own because it sets `-Zbuild-std`
/// which slows things down.
fn erasure_check(paths: &CreusotPaths) {
    let build_once = |erasure_check, msg: &str| {
        print!("{msg}");
        std::io::stdout().flush().unwrap();
        let output = build_creusot_std(paths, false, false, erasure_check, false).unwrap();
        if !output.status.success() {
            println!("failed");
            if !output.stderr.is_empty() {
                println!("{}", std::str::from_utf8(&output.stderr).unwrap());
            }
            std::process::exit(1)
        }
        println!("ok")
    };
    // The first build is in warning mode
    // (1) in case there is a stale _creusot_erasure/creusot_std (it get rewritten at the end)
    // (2) to check that warning mode doesn't error
    build_once(ErasureCheck::Warn, "Collect #[erasure] requests... ");
    fs::remove_dir_all("target/creusot").unwrap();
    build_once(ErasureCheck::Error, "Check #[erasure]... ");
}
