//! Compiles `program.c` against the header with the system C compiler,
//! links it to the library, and runs it. Skipped with a message when there
//! is no `cc`.

use std::path::{Path, PathBuf};
use std::process::Command;

/// The directory holding the built library: the test binary is in its
/// `deps` folder.
fn library_directory() -> PathBuf {
    let executable = std::env::current_exe().unwrap();
    executable.parent().unwrap().parent().unwrap().to_path_buf()
}

fn library_name() -> &'static str {
    if cfg!(target_os = "macos") {
        "libcedar_c.dylib"
    } else if cfg!(windows) {
        "cedar_c.dll"
    } else {
        "libcedar_c.so"
    }
}

#[test]
#[ignore = "slow: compiles and runs a C program (about a second)"]
fn a_c_program_uses_the_api_end_to_end() {
    if Command::new("cc").arg("--version").output().is_err() {
        eprintln!("skipped: no C compiler `cc` on this system");
        return;
    }
    if cfg!(windows) {
        eprintln!("skipped: the C program test links with `cc` flags for macOS and Linux");
        return;
    }
    let crate_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let libraries = library_directory();
    if !libraries.join(library_name()).exists() {
        // `cargo test` builds only the rlib; build the shared library into
        // the same target directory (the test binary's profile is debug).
        let target = libraries.parent().unwrap();
        let built = Command::new(env!("CARGO"))
            .args(["build", "--quiet", "--package", "cedar-c"])
            .env("CARGO_TARGET_DIR", target)
            .status()
            .unwrap();
        assert!(built.success(), "could not build the cedar-c library");
    }
    assert!(
        libraries.join(library_name()).exists(),
        "the library is not built at {}",
        libraries.display()
    );
    let output_directory =
        std::env::temp_dir().join(format!("cedar-c-program-{}", std::process::id()));
    std::fs::create_dir_all(&output_directory).unwrap();
    let program = output_directory.join("program");
    let compiled = Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"])
        .arg("-I")
        .arg(crate_root.join("include"))
        .arg(crate_root.join("tests/c/program.c"))
        .arg("-L")
        .arg(&libraries)
        .arg("-lcedar_c")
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
        .env("CEDAR_CACHE", "off")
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
