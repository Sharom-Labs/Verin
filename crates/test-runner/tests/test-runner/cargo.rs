use std::path::PathBuf;

use cedar_test_runner::cargo::{TestBinary, parse_artifacts};
use cedar_test_runner::selection::PackageGraph;
use cedar_test_support::start;

#[test]
fn test_executables_are_found_in_cargo_messages() {
    let _test = start();
    let mut graph = PackageGraph::default();
    graph
        .directories
        .insert("cedar-kernel".into(), PathBuf::from("/w/crates/kernel"));
    let messages = r#"{"reason":"compiler-artifact","manifest_path":"/w/crates/kernel/Cargo.toml","target":{"kind":["lib"],"name":"cedar_kernel"},"profile":{"test":false},"executable":null}
{"reason":"compiler-artifact","manifest_path":"/w/crates/kernel/Cargo.toml","target":{"kind":["lib"],"name":"cedar_kernel"},"profile":{"test":true},"executable":"/w/target/debug/deps/cedar_kernel-1"}
{"reason":"compiler-artifact","manifest_path":"/w/crates/kernel/Cargo.toml","target":{"kind":["test"],"name":"kernel"},"profile":{"test":true},"executable":"/w/target/debug/deps/kernel-2"}
{"reason":"build-finished","success":true}
Compiling noise"#;
    let binaries = parse_artifacts(messages, &graph);
    let binary = |target: &str, executable: &str| TestBinary {
        package: "cedar-kernel".into(),
        target: target.into(),
        executable: PathBuf::from(executable),
        directory: PathBuf::from("/w/crates/kernel"),
    };
    assert_eq!(
        binaries,
        [
            binary("lib", "/w/target/debug/deps/cedar_kernel-1"),
            binary("kernel", "/w/target/debug/deps/kernel-2")
        ]
    );
}
