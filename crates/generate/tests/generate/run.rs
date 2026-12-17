use std::process::Command;

use cedar_generate::run;

use crate::support::*;

fn arguments(list: &[&str]) -> Vec<String> {
    list.iter().map(|argument| (*argument).to_owned()).collect()
}

#[test]
fn check_fails_until_written() {
    let root = TemporaryRoot::new();
    let path = root.path().to_str().unwrap();
    assert_eq!(run(&arguments(&["--check", "--root", path]), &seed()), 1);
    assert_eq!(run(&arguments(&["--root", path]), &seed()), 0);
    assert_eq!(run(&arguments(&["--check", "--root", path]), &seed()), 0);
}

#[test]
fn invalid_declarations_fail_without_writing() {
    let root = TemporaryRoot::new();
    let broken = cedar_declarations::Operation {
        documentation: "",
        ..EXTRA
    };
    assert_eq!(
        run(
            &arguments(&["--root", root.path().to_str().unwrap()]),
            &[&broken]
        ),
        1
    );
    assert!(!root.join("crates").exists());
}

#[test]
fn unknown_arguments_are_usage_errors() {
    assert_eq!(run(&arguments(&["--chek"]), &seed()), 2);
    assert_eq!(run(&arguments(&["--root"]), &seed()), 2);
}

/// End to end through the binary. Slower than the rest (it starts a
/// process), so it is the one test here allowed to exceed 1 ms.
#[test]
fn end_to_end_the_binary_writes_then_checks_clean() {
    let root = TemporaryRoot::new();
    let binary = env!("CARGO_BIN_EXE_cedar-generate");
    let status = |extra: &[&str]| {
        Command::new(binary)
            .args(extra)
            .arg("--root")
            .arg(root.path())
            .output()
            .unwrap()
            .status
            .code()
    };
    assert_eq!(status(&["--check"]), Some(1));
    assert_eq!(status(&[]), Some(0));
    assert_eq!(status(&["--check"]), Some(0));
}
