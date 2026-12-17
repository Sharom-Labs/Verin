//! Talking to cargo: workspace metadata and building test binaries.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::Value;

use crate::selection::PackageGraph;

/// A built test executable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestBinary {
    pub package: String,
    /// The test target's name, or `lib` for the library's unit tests.
    pub target: String,
    pub executable: PathBuf,
    /// The package directory (tests run there, as under `cargo test`).
    pub directory: PathBuf,
}

/// `cargo metadata` for the workspace in the current directory.
pub fn metadata() -> Result<Value, String> {
    let output = Command::new("cargo")
        .args(["metadata", "--format-version", "1"])
        .stderr(Stdio::inherit())
        .output()
        .map_err(|error| format!("cannot run cargo metadata: {error}"))?;
    if !output.status.success() {
        return Err("cargo metadata failed".to_string());
    }
    serde_json::from_slice(&output.stdout)
        .map_err(|error| format!("cannot read cargo metadata: {error}"))
}

/// Builds the test binaries of `packages` (all workspace members when
/// `None`). Compiler messages stream to stderr. `--tests` builds only test
/// targets: plain `cargo test` would also link every example against the
/// whole engine and build libraries for doc tests, which the runner never
/// runs (clippy's `--all-targets` still checks both).
pub fn build(
    graph: &PackageGraph,
    packages: Option<&BTreeSet<String>>,
) -> Result<Vec<TestBinary>, String> {
    let mut command = Command::new("cargo");
    command.args([
        "test",
        "--no-run",
        "--tests",
        "--message-format=json-render-diagnostics",
    ]);
    match packages {
        None => {
            command.arg("--workspace");
        }
        Some(packages) => {
            for package in packages {
                command.args(["--package", package]);
            }
        }
    }
    let output = command
        .stderr(Stdio::inherit())
        .output()
        .map_err(|error| format!("cannot run cargo test --no-run: {error}"))?;
    if !output.status.success() {
        return Err("building the tests failed".to_string());
    }
    Ok(parse_artifacts(
        &String::from_utf8_lossy(&output.stdout),
        graph,
    ))
}

/// The test executables in cargo's JSON messages.
pub fn parse_artifacts(messages: &str, graph: &PackageGraph) -> Vec<TestBinary> {
    let mut binaries = Vec::new();
    for line in messages.lines() {
        let Ok(message) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        if message.get("reason").and_then(Value::as_str) != Some("compiler-artifact")
            || message.pointer("/profile/test").and_then(Value::as_bool) != Some(true)
        {
            continue;
        }
        let Some(executable) = message.get("executable").and_then(Value::as_str) else {
            continue;
        };
        let Some(manifest) = message.get("manifest_path").and_then(Value::as_str) else {
            continue;
        };
        let directory = Path::new(manifest)
            .parent()
            .unwrap_or(Path::new("."))
            .to_path_buf();
        let Some(package) = graph.package_of(&directory.join("Cargo.toml")) else {
            continue;
        };
        let kinds: Vec<&str> = message
            .pointer("/target/kind")
            .and_then(Value::as_array)
            .map(|kinds| kinds.iter().filter_map(Value::as_str).collect())
            .unwrap_or_default();
        let name = message
            .pointer("/target/name")
            .and_then(Value::as_str)
            .unwrap_or("?");
        let target = if kinds.iter().any(|kind| kind.contains("lib")) {
            "lib"
        } else {
            name
        };
        binaries.push(TestBinary {
            package: package.to_string(),
            target: target.to_string(),
            executable: PathBuf::from(executable),
            directory,
        });
    }
    binaries
}
