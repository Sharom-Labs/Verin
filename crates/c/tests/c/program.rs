//! Compile both C programs against the installed header and shared library.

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
    exercise("c");
}

#[test]
#[ignore = "slow: compiled session contract, run explicitly by the gate"]
fn session_contract() {
    exercise("session");
}

pub(super) fn build() -> PathBuf {
    // The tests build only the rlib; build the shared library (its own
    // crate) into the same target directory and profile (debug), every
    // time, so a library left from an older build is never the one tested.
    let target = target_directory();
    let libraries = target.join("debug");
    let built = Command::new(env!("CARGO"))
        .args(["build", "--quiet"])
        .args(["--package", "verin-c-library"])
        .env("CARGO_TARGET_DIR", &target)
        .status()
        .unwrap();
    assert!(built.success(), "could not build the verin-c library");

    libraries
}

fn exercise(suite: &str) {
    let crate_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let libraries = build();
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
        .arg("-lverin_c")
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
