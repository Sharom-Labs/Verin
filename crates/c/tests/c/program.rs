//! Compiles `program.c` against the header with the system C compiler,
//! links it to the library, and runs it. The gate also exercises the private
//! session contract against its own library, never the installed ABI.

use std::path::{Path, PathBuf};
use std::process::Command;

/// The target directory: Cargo's scratch directory for integration tests
/// is its `tmp` folder.
fn target_directory() -> PathBuf {
    Path::new(env!("CARGO_TARGET_TMPDIR"))
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
#[ignore = "slow: compiles and runs a C program (about a second)"]
fn a_c_program_uses_the_api_end_to_end() {
    exercise("c", "verin_c", &["--package", "verin-c-library"], false);
}

#[test]
#[ignore = "slow: compiled session contract, run explicitly by the gate"]
fn session_contract() {
    exercise(
        "session",
        "session_contract",
        &["--package", "verin-c", "--example", "session_contract"],
        true,
    );
}

pub(super) fn build(args: &[&str], example: bool) -> PathBuf {
    // The tests build only the rlib; build the shared library (its own
    // crate) into the same target directory and profile (debug), every
    // time, so a library left from an older build is never the one tested.
    let target = target_directory();
    let mut libraries = target.join("debug");
    if example {
        libraries.push("examples");
    }
    let built = Command::new(env!("CARGO"))
        .args(["build", "--quiet"])
        .args(args)
        .env("CARGO_TARGET_DIR", &target)
        .status()
        .unwrap();
    assert!(built.success(), "could not build the verin-c library");

    libraries
}

fn exercise(suite: &str, library: &str, args: &[&str], example: bool) {
    let crate_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let libraries = build(args, example);
    let output_directory =
        std::env::temp_dir().join(format!("verin-c-{suite}-{}", std::process::id()));
    std::fs::create_dir_all(&output_directory).unwrap();
    let program = output_directory.join("program");
    let compiled = Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"])
        .arg("-I")
        .arg(crate_root.join("include"))
        .arg(crate_root.join("tests").join(suite).join("program.c"))
        .arg("-L")
        .arg(&libraries)
        .arg(format!("-l{library}"))
        .arg(format!("-Wl,-rpath,{}", libraries.display()))
        .arg("-o")
        .arg(&program)
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "compiling failed:\n{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    let ran = Command::new(&program)
        .current_dir(&output_directory)
        .env("VERIN_CACHE", "off")
        .output()
        .unwrap();
    std::fs::remove_dir_all(&output_directory).ok();
    assert!(
        ran.status.success() && String::from_utf8_lossy(&ran.stdout).trim() == "ok",
        "the program failed:\n{}{}",
        String::from_utf8_lossy(&ran.stdout),
        String::from_utf8_lossy(&ran.stderr)
    );
}
