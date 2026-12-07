use crate::CREUSOT_STD_VERSION;
use anyhow::{Result, anyhow, bail};
use clap::Parser;
use creusot_setup::creusot_paths;
use std::{
    env, fs,
    io::{ErrorKind::AlreadyExists, Write},
    path::{Path, PathBuf},
};
use toml_edit::{InlineTable, TableLike};

#[derive(Debug, Parser)]
pub struct NewArgs {
    /// Package name
    pub name: String,
    #[clap(flatten)]
    pub args: NewInitArgs,
}

#[derive(Debug, Parser)]
pub struct InitArgs {
    /// Package name (default: name of the current directory)
    pub name: Option<String>,
    #[clap(flatten)]
    pub args: NewInitArgs,
}

/// Shared arguments for `new` and `init`
#[derive(Debug, Parser)]
pub struct NewInitArgs {
    /// Create main.rs
    #[clap(long)]
    pub main: bool,
    /// Create test directory
    #[clap(long)]
    pub tests: bool,
    /// Disable standard library
    #[clap(long)]
    pub no_std: bool,
}

fn cargo_template(name: &str, no_std: bool) -> String {
    let creusot_std = if no_std {
        format!("{{ version = \"{CREUSOT_STD_VERSION}\", default-features = false }}")
    } else {
        format!("\"{CREUSOT_STD_VERSION}\"")
    };
    format!(
        r#"[package]
name = "{name}"
version = "0.1.0"
edition = "2024"

[dependencies]
creusot-std = {creusot_std}

[lints.rust]
unexpected_cfgs = {{ level = "warn", check-cfg = ['cfg(creusot)'] }}
"#
    )
}

fn bin_template(name: &str) -> String {
    let name = name.replace("-", "_");
    format!(
        r#"#[allow(unused_imports)]
use creusot_std::prelude::*;
use {name}::*;

fn main() {{
    assert!(add_one(2) == 3);
    println!("Hello, world!");
}}
"#
    )
}

const TEST_TEMPLATE: &str = r#"#[allow(unused_imports)]
use creusot_std::prelude::*;

#[test]
fn it_works() {
    assert_eq!(2 + 2, 4);
}
"#;

const LIB_TEMPLATE: &str = r#"use creusot_std::prelude::*;

#[requires(a@ < i64::MAX@)]
#[ensures(result@ == a@ + 1)]
pub fn add_one(a: i64) -> i64 {
    a + 1
}
"#;

pub fn new(args: NewArgs) -> Result<()> {
    validate_name(&args.name)?;
    if args.args.main && args.args.no_std {
        return Err(anyhow!(
            "Cannot create main file in no-std mode, as 'fn main()' depends on 'std'."
        ));
    };
    let path = Path::new(&args.name);
    fs::create_dir(path).map_err(|e| {
        if e.kind() == std::io::ErrorKind::AlreadyExists {
            anyhow!("Directory '{}' already exists", path.display())
        } else {
            e.into()
        }
    })?;
    create_project(&args.name, path, args.args)
}

pub fn init(args: InitArgs) -> Result<()> {
    let name = match args.name {
        None => {
            // Use name of the current directory
            let current_dir = std::env::current_dir()?;
            current_dir
                .file_name()
                .and_then(|name| name.to_str())
                .ok_or_else(|| anyhow!("Could not determine project name"))?
                .to_string()
        }
        Some(name) => name,
    };
    validate_name(&name)?;
    create_project(&name, Path::new(""), args.args)
}

pub fn create_project(name: &str, path: &Path, args: NewInitArgs) -> Result<()> {
    let paths = creusot_paths();
    let cargo_toml = path.join("Cargo.toml");
    if cargo_toml.exists() {
        patch_dep(&cargo_toml)?;
    } else {
        // Rust files are only generated if there wasn't already a Cargo.toml
        write(&cargo_toml, &cargo_template(&name, args.no_std));
        if args.tests {
            let mut tests = path.join("tests");
            println!("{}/", tests.display());
            fs::create_dir_all(&tests)?;
            tests.push("test.rs");
            write(&tests, TEST_TEMPLATE);
        }
        let src = path.join("src");
        println!("{}/", src.display());
        fs::create_dir_all(src)?;
        if args.main {
            write(&path.join("src/main.rs"), &bin_template(&name));
        }
        let lib = path.join("src/lib.rs");
        if args.no_std {
            write(&lib, format!("#![no_std]\n{LIB_TEMPLATE}").as_str())
        } else {
            write(&lib, LIB_TEMPLATE)
        }
    }
    let root = if let Some(mut parent) = find_parent_cargo_toml(path) {
        eprintln!("Info: It seems that you are in a workspace (found {}).", parent.display());
        parent.pop();
        parent
    } else {
        path.to_path_buf()
    };
    let why3find_json = paths.why3find_json();
    copy(&why3find_json, &root.join("why3find.json"));
    write(&root.join(".gitignore"), "target\n_creusot_erasure\n*.coma\n.why3find\n.cargo");
    update_cargo_config(&root)?;
    Ok(())
}

fn find_parent_cargo_toml(mut path: &Path) -> Option<PathBuf> {
    while let Some(parent) = path.parent() {
        path = parent;
        let cargo_toml = path.join("Cargo.toml");
        if cargo_toml.exists() {
            return Some(cargo_toml);
        }
    }
    None
}

fn validate_name(name: &str) -> Result<()> {
    if !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_') {
        return Err(anyhow!(
            "Invalid name {name}, must contain only 'a-z', 'A-Z', '0-9', '-', or '_'",
        ));
    }
    Ok(())
}

/// Do nothing if the target exists.
fn copy(src: &Path, dst: &Path) {
    if dst.exists() {
        return;
    }
    println!("{}: created", dst.display());
    if let Err(e) = fs::copy(src, dst) {
        panic!("{}: error ({e})", dst.display());
    }
}

/// Add or update creusot-std in Cargo.toml:
///
/// ```toml
/// [dependencies]
/// creusot-std = "X.Y.Z"
/// ```
fn patch_dep(cargo_toml_path: &Path) -> Result<()> {
    let cargo_toml = std::fs::read_to_string(cargo_toml_path)?;
    let mut cargo_toml = cargo_toml.parse::<toml_edit::DocumentMut>()?;
    if cargo_toml.contains_key("package") {
        implicit_table(cargo_toml.as_table_mut(), "dependencies")["creusot-std"] =
            toml_edit::value(CREUSOT_STD_VERSION);
    } else {
        eprintln!(
            "No [package] found in Cargo.toml. Not updating dependencies. If this is a Cargo workspace, you may update the dependencies of a package in <DIR> individually with `cargo creusot new <DIR>`"
        );
    }
    let mut file = std::fs::File::create(cargo_toml_path)?;
    file.write_all(cargo_toml.to_string().as_bytes())?;
    Ok(())
}

fn update_cargo_config(path: &Path) -> Result<()> {
    if env::var("CREUSOT_DISABLE_INIT_CONFIG").is_ok() {
        return Ok(());
    }
    let config_path = path.join(".cargo/config.toml");
    if !config_path.exists() {
        // Skip update if config.toml exists outside of the project
        let mut path = path;
        while let Some(parent) = path.parent() {
            path = parent;
            if parent.join(".cargo/config.toml").exists() {
                return Ok(());
            }
        }
    }
    fs::create_dir_all(&config_path.parent().unwrap())?;
    let creusot_std_path = if CREUSOT_STD_VERSION.ends_with("dev") {
        Some(Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().join("creusot-std"))
    } else {
        None
    };
    if config_path.exists() {
        patch_cargo_config(&config_path, creusot_std_path)?;
    } else if let Some(creusot_std_path) = creusot_std_path {
        write(
            &config_path,
            &format!(
                "[patch.crates-io]\ncreusot-std = {{ path = \"{}\" }}",
                creusot_std_path.display()
            ),
        )
    }
    Ok(())
}

fn patch_cargo_config(config_path: &Path, creusot_std_path: Option<PathBuf>) -> Result<()> {
    let mut config = std::fs::read_to_string(config_path)?.parse::<toml_edit::DocumentMut>()?;
    if let Some(creusot_std_path) = creusot_std_path {
        let Some(patch) = implicit_table(config.as_table_mut(), "patch").as_table_like_mut() else {
            bail!("[patch] is not a table")
        };
        let Some(crates_io) = implicit_table(patch, "crates-io").as_table_like_mut() else {
            bail!("[patch.crates-io] is not a table")
        };
        let creusot_std =
            crates_io.entry("creusot-std").or_insert_with(|| InlineTable::new().into());
        let creusot_std_path = creusot_std_path.to_str().unwrap();
        let cur_path = &mut creusot_std["path"];
        if cur_path.as_str() == Some(creusot_std_path) {
            return Ok(());
        }
        *cur_path = creusot_std_path.into();
    } else {
        let Some(patch) = config.as_table_mut().get_mut("patch") else { return Ok(()) };
        let Some(patch) = patch.as_table_mut() else { return Ok(()) };
        let Some(crates_io) = patch.get_mut("crates-io") else { return Ok(()) };
        let Some(crates_io) = crates_io.as_table_mut() else { return Ok(()) };
        crates_io.remove("creusot-std");
        if crates_io.is_empty() {
            patch.remove("crates-io");
        }
        if patch.is_empty() {
            config.as_table_mut().remove("patch");
        }
    }
    if config.is_empty() {
        println!("{}: removed", config_path.display());
        fs::remove_file(config_path)?;
    } else {
        println!("{}: updated", config_path.display());
        fs::write(config_path, config.to_string())?;
    }
    Ok(())
}

/// Do not overwrite existing file.
/// Warn if writing fails, then return.
fn write(path: &Path, contents: &str) {
    match fs::File::create_new(path).and_then(|mut file| file.write_all(contents.as_ref())) {
        Ok(()) => {
            println!("{}: created", path.display())
        }
        Err(e) => {
            if e.kind() != AlreadyExists {
                println!("{}: error ({e})", path.display())
            }
        }
    }
}

/// Get the value for the key if it exists.
/// If the key doesn't exist, insert a `Table` and mark it implicit.
///
/// We don't just use `Index` (`toml[key]`) because it creates an
/// `InlineTable` instead of a `Table`.
/// And we call `set_implicit` because otherwise we would get an empty `[patch]`
/// table next to `[patch.crates-io]` to appear in our generated toml file.
fn implicit_table<'a, T: TableLike + ?Sized>(
    toml: &'a mut T,
    key: &'a str,
) -> &'a mut toml_edit::Item {
    toml.entry(key).or_insert_with(|| {
        let mut table = toml_edit::Table::new();
        table.set_implicit(true);
        table.into()
    })
}
