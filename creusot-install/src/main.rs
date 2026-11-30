use anyhow::{Context as _, anyhow, bail};
use clap::*;
use creusot_setup::{self as setup, Binary, CreusotPaths, tools_versions_urls::*};
use std::{
    fs, io,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(Clone, Copy)]
pub struct ManagedBinary {
    pub bin: setup::Binary,
    /// `None` if no binary release exists for this platform; the tool is then
    /// installed from `opam_package` if set, or must be supplied with `--external`.
    url: &'static Option<Url>,
    download: fn(&Url, &Path, &Path, &Args) -> anyhow::Result<()>,
    /// Opam package providing the tool, installed (at version `bin.version`) in
    /// its own Opam switch when there is no binary release for this platform.
    opam_package: Option<&'static str>,
}

const ALTERGO: ManagedBinary = ManagedBinary {
    bin: setup::ALTERGO,
    url: &URLS.altergo,
    download: download_from_url_with_cache,
    opam_package: Some("alt-ergo"),
};

const Z3: ManagedBinary = ManagedBinary {
    bin: setup::Z3,
    url: &URLS.z3,
    download: download_z3_from_url,
    opam_package: None,
};

const CVC4: ManagedBinary = ManagedBinary {
    bin: setup::CVC4,
    url: &URLS.cvc4,
    download: download_from_url_with_cache,
    opam_package: None,
};

const CVC5: ManagedBinary = ManagedBinary {
    bin: setup::CVC5,
    url: &URLS.cvc5,
    download: download_cvc5_from_url,
    opam_package: None,
};

const COLIBRI2: ManagedBinary = ManagedBinary {
    bin: setup::COLIBRI2,
    url: &URLS.colibri2,
    download: download_from_url_with_cache,
    opam_package: Some("colibri2"),
};

/// Install Creusot
#[derive(Debug, Parser)]
struct Args {
    /// Only build these components. Build all if empty.
    components: Vec<Component>,
    /// Look-up <TOOL> from PATH instead of using the built-in version
    #[arg(long, value_name = "TOOL")]
    external: Vec<SetupTool>,
    /// Set the number of available threads for Why3
    #[arg(long)]
    provers_parallelism: Option<usize>,
    /// Only print commands that will write anything
    #[arg(long)]
    dry_run: bool,
}

#[derive(Debug, ValueEnum, Clone, Copy, Hash, PartialEq, Eq)]
enum Component {
    /// Only build prelude
    BuildPrelude,
    /// Install Creusot prelude (a Why3 library)
    Prelude,
    /// Install Why3 and Why3find
    Why3,
    CargoCreusot,
    CreusotRustc,
    Provers,
    /// Install config files `why3.conf` and `why3find.json`
    Why3Conf,
    /// Set up `.cargo/config.toml`
    CargoCreusotConfig,
}

#[derive(Debug, ValueEnum, Clone, Copy, PartialEq)]
enum SetupTool {
    AltErgo,
    Z3,
    CVC4,
    CVC5,
    Colibri2,
}

impl Args {
    fn comment(&self) {
        if self.dry_run {
            print!("echo ");
        }
    }

    fn run(&self, mut cmd: Command) -> anyhow::Result<()> {
        if self.dry_run {
            println!("{:?}", cmd);
        } else if !cmd.status()?.success() {
            bail!("Failed: {:?}", cmd)
        }
        Ok(())
    }

    fn create_dir_all(&self, path: &Path) -> anyhow::Result<()> {
        if self.dry_run {
            println!("mkdir -p {}", path.display());
        } else {
            fs::create_dir_all(path)?;
        }
        Ok(())
    }

    fn copy(&self, src: &Path, dst: &Path) -> anyhow::Result<()> {
        if self.dry_run {
            println!("cp {} {}", src.display(), dst.display());
        } else {
            // Remove dst first in case it is a (possibly broken) symlink;
            // fs::copy would otherwise follow the symlink and fail.
            let _ = fs::remove_file(dst);
            fs::copy(src, dst)?;
        }
        Ok(())
    }

    fn symlink_file<P: AsRef<Path>, Q: AsRef<Path>>(
        &self,
        original: P,
        link: Q,
    ) -> anyhow::Result<()> {
        if self.dry_run {
            println!("ln -sf {} {}", original.as_ref().display(), link.as_ref().display());
        } else {
            let _ = fs::remove_file(&link);
            #[cfg(unix)]
            {
                std::os::unix::fs::symlink(original, link)?;
            }
            #[cfg(windows)]
            {
                std::os::windows::fs::symlink_file(original, link)?;
            }
        }
        Ok(())
    }

    fn remove_dir_all(&self, path: &Path) -> anyhow::Result<()> {
        if self.dry_run {
            println!("rm -rf {}", path.display());
        } else {
            fs::remove_dir_all(path)?;
        }
        Ok(())
    }

    fn contains(&self, c: Component) -> bool {
        self.components.is_empty() || self.components.contains(&c)
    }
}

fn main() -> anyhow::Result<()> {
    let args = Args::parse();
    install(&args)
}

fn install(args: &Args) -> anyhow::Result<()> {
    let paths: CreusotPaths = setup::creusot_paths();
    create_dirs(&paths, args)?;
    use Component::*;
    if args.contains(Why3) {
        install_why3(&paths, args)?;
    }
    if args.contains(BuildPrelude) || args.contains(Prelude) {
        build_prelude(args)?;
    }
    if args.contains(Prelude) {
        install_prelude(&paths, args)?;
    }
    if args.contains(CargoCreusot) {
        install_cargo_creusot(args)?;
    }
    if args.contains(CreusotRustc) {
        install_creusot_rustc(&paths, args)?;
    }
    if args.contains(Provers) {
        install_provers(&paths, &args)?;
    }
    if args.contains(Why3Conf) {
        install_config(&paths, &args)?;
    }
    if args.contains(CargoCreusotConfig) {
        cargo_creusot_config(args)?;
    }
    Ok(())
}

fn create_dirs(paths: &CreusotPaths, args: &Args) -> anyhow::Result<()> {
    args.create_dir_all(&paths.config_dir())?;
    args.create_dir_all(&paths.why3find_libs().join("packages/creusot/creusot"))?;
    args.create_dir_all(&paths.bin())?;
    Ok(())
}

fn install_why3(paths: &CreusotPaths, args: &Args) -> anyhow::Result<()> {
    args.comment();
    println!("Installing Why3 and Why3find...");
    let switch_dir = opam_switch(paths);
    let opam_dir = switch_dir.join("_opam");
    if fs::exists(&opam_dir)? {
        // Upgrade existing switch
        args.copy("creusot-deps.opam".as_ref(), &switch_dir.join("creusot-deps.opam"))?;
        let mut cmd = Command::new("opam");
        cmd.args(["install", "--yes", "--update-invariant", "--switch"])
            .arg(&switch_dir)
            .arg(switch_dir);
        args.run(cmd)?;
    } else {
        args.create_dir_all(&switch_dir)?;
        args.copy("creusot-deps.opam".as_ref(), &switch_dir.join("creusot-deps.opam"))?;
        let mut cmd = Command::new("opam");
        cmd.args(["switch", "create", "-y"]).arg(switch_dir);
        args.run(cmd)?;
    }
    args.symlink_file(opam_dir.join("bin/why3"), paths.why3())?;
    args.symlink_file(opam_dir.join("bin/why3find"), paths.why3find())?;
    Ok(())
}

/// Pick opam switch location depending on OS.
/// On macOS we use "$HOME/.creusot" instead of the data directory
/// because Opam fails at handling the space in "Application Support".
#[cfg(not(target_os = "macos"))]
fn opam_switch(cfg: &CreusotPaths) -> PathBuf {
    cfg.data_dir().into() // return a PathBuf because the MacOS version must do so.
}

#[cfg(target_os = "macos")]
fn opam_switch(_: &CreusotPaths) -> PathBuf {
    directories::BaseDirs::new().expect("could not find home").home_dir().join(".creusot")
}

fn install_cargo_creusot(args: &Args) -> anyhow::Result<()> {
    args.comment();
    println!("Installing cargo-creusot...");
    let mut cmd = Command::new("cargo");
    cmd.args(["install", "--path", "cargo-creusot", "--quiet"]);
    args.run(cmd)
}

fn install_creusot_rustc(paths: &setup::CreusotPaths, args: &Args) -> anyhow::Result<()> {
    args.comment();
    println!("Installing creusot-rustc...");
    let toolchain = setup::toolchain_channel();
    // Ignore error if dir doesn't exist
    let _ = args.remove_dir_all(&paths.data_dir().join("toolchains"));
    // Usually ~/.local/share/creusot/toolchains/nightly-YYYY-MM-DD/
    let toolchain_dir = &setup::toolchain_dir(paths.data_dir(), &toolchain);
    let mut cmd = Command::new("cargo");
    cmd.args(["install", "--path", "creusot-rustc", "--quiet", "--root"]).arg(toolchain_dir);
    args.run(cmd)
}

fn install_provers(paths: &setup::CreusotPaths, args: &Args) -> anyhow::Result<()> {
    args.create_dir_all(&paths.cache_dir())?;
    for (bin, tool) in [
        (ALTERGO, SetupTool::AltErgo),
        (Z3, SetupTool::Z3),
        (CVC4, SetupTool::CVC4),
        (CVC5, SetupTool::CVC5),
        (COLIBRI2, SetupTool::Colibri2),
    ] {
        if args.external.contains(&tool) {
            // create symbolic links for external tools
            args.symlink_file(get_path(bin.bin, args)?, paths.bin().join(bin.bin.binary_name))?;
        } else if let Some(url) = bin.url {
            // download binaries for builtins
            download(bin, url, &paths.cache_dir(), &paths.bin(), args)?;
        } else if let Some(package) = bin.opam_package {
            // build from source with opam, in Creusot's switch
            install_from_opam(bin, package, paths, args).with_context(|| {
                format!(
                    "Failed to install {} with opam. Install it separately and re-run with `--external {}`.",
                    bin.bin.display_name,
                    format!("{tool:?}").to_lowercase(),
                )
            })?;
        } else {
            eprintln!(
                "Skipping {}: no binary release for this platform. \
                 Install it separately and re-run with `--external {}`.",
                bin.bin.display_name,
                format!("{tool:?}").to_lowercase(),
            );
        }
    }
    Ok(())
}

fn install_from_opam(
    bin: ManagedBinary,
    package: &str,
    paths: &CreusotPaths,
    args: &Args,
) -> anyhow::Result<()> {
    args.comment();
    println!("Install {} {} with opam...", bin.bin.display_name, bin.bin.version);
    // Each prover gets its own switch: the dependencies of provers may conflict with each other
    // (Alt-Ergo 2.6 and Colibri2 0.7 need different versions of Dolmen) or with Why3's.
    let switch_dir = opam_switch(paths).join("provers").join(package);
    let opam_dir = switch_dir.join("_opam");
    if !fs::exists(&opam_dir)? {
        // The switch is created empty: installing the prover pulls in an OCaml compiler.
        args.create_dir_all(&switch_dir)?;
        let mut cmd = Command::new("opam");
        cmd.args(["switch", "create", "--yes", "--empty"]).arg(&switch_dir);
        args.run(cmd)?;
    }
    add_ocamlmklib_opt_hack(&opam_dir.join("bin"), args)?;
    // Use the same OCaml as Why3 (see `creusot-deps.opam`); in an existing switch built with
    // another version, this switches the compiler and rebuilds the prover.
    let ocaml = ocaml_version()?;
    let mut cmd = Command::new("opam");
    cmd.args(["install", "--yes", "--switch"])
        .arg(&switch_dir)
        .arg(format!("ocaml.{ocaml}"))
        .arg(format!("{package}.{}", bin.bin.version));
    args.run(cmd)?;
    args.symlink_file(
        opam_dir.join("bin").join(bin.bin.binary_name),
        paths.bin().join(bin.bin.binary_name),
    )
}

/// The OCaml version pinned in `creusot-deps.opam` by its `"ocaml" {= "<version>"}` dependency.
fn ocaml_version() -> anyhow::Result<String> {
    let opam =
        fs::read_to_string("creusot-deps.opam").context("Failed to read creusot-deps.opam")?;
    opam.lines()
        .find_map(|line| {
            let rest = line.trim().strip_prefix("\"ocaml\"")?.trim().strip_prefix("{")?;
            let rest = rest.trim().strip_prefix("=")?.trim().strip_prefix("\"")?;
            Some(rest[..rest.find('"')?].to_owned())
        })
        .ok_or_else(|| {
            anyhow!("No `\"ocaml\" {{= \"<version>\"}}` dependency in creusot-deps.opam")
        })
}

/// HACK: make the switch provide an `ocamlmklib.opt`, as a symbolic link to its `ocamlmklib`.
///
/// The hand-written `configure` script of mlcuddidl (a dependency of Colibri2) looks up its tools
/// with a `.opt` suffix in the whole `PATH` first, and only then without the suffix. Since OCaml
/// 5.1 (ocaml/ocaml#11993), `ocamlmklib` is only installed in bytecode, with no `ocamlmklib.opt`;
/// older versions installed one. So when another OCaml older than 5.1 is in the `PATH` (e.g. the
/// system's), the script picks its `ocamlmklib.opt`, which links with that OCaml's `ocamlc` and
/// rejects the bytecode files compiled by the switch's OCaml ("not a bytecode object file").
/// During opam builds, the switch's `bin` directory comes first in `PATH`, so this link is found
/// first instead.
///
/// The link is created before `opam install` installs the compiler, so it dangles until then; it
/// only needs to resolve when mlcuddidl is configured, which happens after the compiler is
/// installed. Nothing is done if the switch already has an `ocamlmklib.opt`. If the switch gets an
/// OCaml older than 5.1, its installation replaces the link with its own `ocamlmklib.opt` (both
/// `install` and OCaml's `install-sh` replace a symbolic link instead of writing through it).
///
/// This hack can go when mlcuddidl's `configure` prefers the tools next to the `ocamlc` it finds.
fn add_ocamlmklib_opt_hack(switch_bin: &Path, args: &Args) -> anyhow::Result<()> {
    let link = switch_bin.join("ocamlmklib.opt");
    // `symlink_metadata` so that an existing (even dangling) link counts as existing.
    if fs::symlink_metadata(&link).is_ok() {
        return Ok(());
    }
    args.create_dir_all(switch_bin)?;
    if args.dry_run {
        println!("ln -s ocamlmklib {}", link.display());
        return Ok(());
    }
    #[cfg(unix)]
    std::os::unix::fs::symlink("ocamlmklib", &link)?;
    Ok(())
}

fn build_prelude(args: &Args) -> anyhow::Result<()> {
    let mut cargo = Command::new("cargo");
    cargo.args(["run", "--bin", "prelude-generator"]);
    args.run(cargo)
}

fn install_prelude(paths: &setup::CreusotPaths, args: &Args) -> anyhow::Result<()> {
    args.comment();
    println!("Installing prelude...");
    let out_dir = &paths.why3find_libs().join("packages/creusot/creusot");
    for entry in fs::read_dir::<&Path>("target/creusot/packages/creusot/creusot".as_ref())? {
        let entry = entry?;
        assert!(entry.file_type()?.is_file());
        args.copy(&entry.path(), &out_dir.join(&entry.file_name()))?;
    }
    Ok(())
}

fn install_config(paths: &CreusotPaths, args: &Args) -> anyhow::Result<()> {
    // Default why3find.json for `cargo creusot new`.
    args.copy("why3find.json".as_ref(), &paths.data_dir().join("why3find.json"))?;
    args.copy(
        "creusot-install/creusot_why3.conf".as_ref(),
        &paths.data_dir().join("creusot_why3.conf"),
    )?;
    if args.dry_run {
        println!("cat > {} << EOF", paths.user_why3_conf().display());
        setup::write_default_why3_conf(&mut io::stdout(), args.provers_parallelism)?;
        println!("EOF");
    } else {
        setup::update_why3_conf(paths, args.provers_parallelism)?;
    }
    Ok(())
}

fn cargo_creusot_config(args: &Args) -> anyhow::Result<()> {
    let mut cmd = Command::new("cargo");
    cmd.args(["creusot", "config", "--update"]);
    args.run(cmd)
}

fn get_path(bin: Binary, args: &Args) -> anyhow::Result<PathBuf> {
    let path = bin.detect_path().ok_or(anyhow!(
        "{} not found. Please install {} version {}",
        &bin.display_name,
        &bin.display_name,
        &bin.version
    ))?;
    args.comment();
    println!("Found {} at path: {}", &bin.display_name, &path.display());
    Ok(path)
}

// download helper

pub fn sha256sum(file: &Path) -> anyhow::Result<String> {
    use sha2::{Digest, Sha256};
    let mut hasher = Sha256::new();
    let mut f = fs::File::open(file).context("opening file to hash")?;
    std::io::copy(&mut f, &mut hasher)?;
    Ok(hex::encode(hasher.finalize()))
}

fn download_from_url(url: &Url, dest: &Path, args: &Args) -> anyhow::Result<()> {
    const DOWNLOAD_RETRIES: u32 = 1;
    let mut success = false;
    let mut tries: u32 = 0;
    while !success && tries <= DOWNLOAD_RETRIES {
        if tries > 0 {
            eprintln!("Retrying...")
        };
        let mut curl = Command::new("curl");
        curl.arg(url.url).arg("-fLo").arg(dest);
        args.run(curl)?;
        if args.dry_run {
            return Ok(());
        }
        let file_hash = sha256sum(dest)?;
        if file_hash == url.sha256 {
            success = true
        } else {
            eprintln!("Download failed (wrong hash)");
            let _ = fs::remove_file(dest);
        }
        tries += 1;
    }
    if !success {
        bail!("Download failed after {DOWNLOAD_RETRIES} retries (wrong hash?)")
    };
    Ok(())
}

// looks up [cache_dir] to try to find a cached download; if not, stores the
// result of the download in [cache_dir] (using the hash as the filename).
fn download_from_url_with_cache(
    url: &Url,
    cache_dir: &Path,
    dest: &Path,
    args: &Args,
) -> anyhow::Result<()> {
    let cached_path = cache_dir.join(url.sha256);
    // With --dry-run, skip the checksum which would take a few seconds.
    if !(cached_path.is_file() && (args.dry_run || sha256sum(&cached_path)? == url.sha256)) {
        download_from_url(url, &cached_path, args)?;
    } else {
        args.comment();
        println!("Skipped download (cached)")
    }
    if cached_path != dest {
        args.copy(&cached_path, dest)?;
    }
    Ok(())
}

// download a list [ManagedBinary]s

fn download(
    bin: ManagedBinary,
    url: &Url,
    cache_dir: &Path,
    dest_dir: &Path,
    args: &Args,
) -> anyhow::Result<()> {
    args.comment();
    print!("Install {} {}...", bin.bin.display_name, bin.bin.version);
    if args.dry_run {
        println!()
    }
    let path = dest_dir.join(bin.bin.binary_name);
    let dl = bin.download;
    dl(url, cache_dir, &path, args)?;
    if args.dry_run {
        println!("chmod 755 {}", path.display());
        return Ok(());
    }
    set_executable(&path)
}

// Z3 releases come as a .zip archive that includes many things. We are only
// interested in the z3 binary, so we extract it from the archive and throw away
// the rest.

fn download_z3_from_url(
    url: &Url,
    cache_dir: &Path,
    dest: &Path,
    args: &Args,
) -> anyhow::Result<()> {
    use zip::read::ZipArchive;
    // just use the zip file stored in the cache
    let zip_path = cache_dir.join(url.sha256);
    download_from_url_with_cache(url, cache_dir, &zip_path, args)?;
    if args.dry_run {
        println!(
            "unzip -jo {} */bin/z3 -d {}",
            zip_path.display(),
            dest.parent().unwrap().display()
        );
    } else {
        // extract the z3 binary from the .zip archive
        let zipfile = std::fs::File::open(&zip_path)?;
        let mut archive = ZipArchive::new(zipfile)?;
        // find out the full path of the z3 binary in the archive
        let z3_archive_path = archive
            .file_names()
            .find(|s| s.ends_with("/bin/z3"))
            .map(String::from)
            .ok_or(anyhow!("did not find a bin/z3 binary in the z3 release archive"))?;
        let mut z3zipfile = archive.by_name(&z3_archive_path)?;
        let mut z3file = fs::File::create(dest)?;
        std::io::copy(&mut z3zipfile, &mut z3file)?;
    }
    Ok(())
}

// CVC5 releases come as a .zip archive that includes many things. We are only
// interested in the cvc5 binary, so we extract it from the archive and throw away
// the rest.

fn download_cvc5_from_url(
    url: &Url,
    cache_dir: &Path,
    dest: &Path,
    args: &Args,
) -> anyhow::Result<()> {
    use zip::read::ZipArchive;
    // just use the zip file stored in the cache
    let zip_path = cache_dir.join(url.sha256);
    download_from_url_with_cache(url, cache_dir, &zip_path, args)?;
    if args.dry_run {
        println!(
            "unzip -jo {} */bin/cvc5 -d {}",
            zip_path.display(),
            dest.parent().unwrap().display()
        );
    } else {
        // extract the cvc5 binary from the .zip archive
        let zipfile = std::fs::File::open(&zip_path)?;
        let mut archive = ZipArchive::new(zipfile)?;
        // find out the full path of the cvc5 binary in the archive
        let cvc5_archive_path = archive
            .file_names()
            .find(|s| s.ends_with("/bin/cvc5"))
            .map(String::from)
            .ok_or(anyhow!("did not find a bin/cvc5 binary in the cvc5 release archive"))?;
        let mut cvc5zipfile = archive.by_name(&cvc5_archive_path)?;
        let mut cvc5file = fs::File::create(dest)?;
        std::io::copy(&mut cvc5zipfile, &mut cvc5file)?;
    }
    Ok(())
}

// cross-platform wrappers

fn set_executable(dest: &Path) -> anyhow::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mut perms = fs::metadata(dest)?.permissions();
        perms.set_mode(0o755);
        fs::set_permissions(dest, perms)?;
    }
    Ok(())
}
