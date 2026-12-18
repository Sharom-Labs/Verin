use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use serde_json::json;
use verin_test_runner::selection::{
    BehavioralDependents, NoBehavioralDependents, PackageGraph, select,
};
use verin_test_support::start;

/// execution <- kernel <- core-functions; kernel <- api; docs-only crate.
fn graph() -> PackageGraph {
    let mut graph = PackageGraph::default();
    for (name, dependencies) in [
        ("execution", vec![]),
        ("kernel", vec!["execution"]),
        ("core-functions", vec!["kernel"]),
        ("api", vec!["kernel"]),
        ("printing", vec![]),
    ] {
        graph
            .directories
            .insert(name.into(), PathBuf::from("/w/crates").join(name));
        graph.dependencies.insert(
            name.into(),
            dependencies.into_iter().map(String::from).collect(),
        );
    }
    graph
}

fn names(set: &BTreeSet<String>) -> Vec<&str> {
    set.iter().map(String::as_str).collect()
}

#[test]
fn a_change_selects_its_crate_and_compile_dependents() {
    let _test = start();
    let selection = select(
        &graph(),
        Path::new("/w"),
        &["/w/crates/kernel/src/node.rs".into()],
        &NoBehavioralDependents,
    );
    assert_eq!(names(&selection.changed), ["kernel"]);
    assert_eq!(
        names(&selection.selected),
        ["api", "core-functions", "kernel"]
    );
    assert!(!selection.everything);
}

#[test]
fn files_outside_crates_select_nothing_unless_workspace_wide() {
    let _test = start();
    let graph = graph();
    let docs = select(
        &graph,
        Path::new("/w"),
        &["/w/docs/design/index.md".into()],
        &NoBehavioralDependents,
    );
    assert!(docs.selected.is_empty());
    let lock = select(
        &graph,
        Path::new("/w"),
        &["/w/Cargo.lock".into()],
        &NoBehavioralDependents,
    );
    assert!(lock.everything);
    assert_eq!(lock.selected.len(), 5);
}

#[test]
fn behavioral_dependents_extend_the_selection() {
    let _test = start();
    /// Pretends `printing` calls a kernel operation through `ctx`.
    struct PrintingCallsKernel;
    impl BehavioralDependents for PrintingCallsKernel {
        fn dependents(&self, changed: &BTreeSet<String>) -> BTreeSet<String> {
            if changed.contains("core-functions") {
                ["printing".to_string()].into()
            } else {
                BTreeSet::new()
            }
        }
    }
    let selection = select(
        &graph(),
        Path::new("/w"),
        &["/w/crates/execution/src/run.rs".into()],
        &PrintingCallsKernel,
    );
    assert_eq!(
        names(&selection.selected),
        ["api", "core-functions", "execution", "kernel", "printing"]
    );
}

#[test]
fn the_graph_comes_from_cargo_metadata() {
    let _test = start();
    let metadata = json!({
        "workspace_members": ["id-kernel", "id-execution"],
        "packages": [
            {"id": "id-kernel", "name": "verin-kernel", "manifest_path": "/w/crates/kernel/Cargo.toml"},
            {"id": "id-execution", "name": "verin-execution", "manifest_path": "/w/crates/execution/Cargo.toml"},
            {"id": "id-serde", "name": "serde", "manifest_path": "/registry/serde/Cargo.toml"}
        ],
        "resolve": {"nodes": [
            {"id": "id-kernel", "deps": [{"pkg": "id-execution"}, {"pkg": "id-serde"}]},
            {"id": "id-execution", "deps": []},
            {"id": "id-serde", "deps": []}
        ]}
    });
    let graph = PackageGraph::from_metadata(&metadata).unwrap();
    assert_eq!(
        graph.directories.keys().collect::<Vec<_>>(),
        ["verin-execution", "verin-kernel"]
    );
    assert_eq!(
        names(&graph.dependencies["verin-kernel"]),
        ["verin-execution"]
    );
    assert_eq!(
        graph.package_of(Path::new("/w/crates/kernel/tests/kernel/main.rs")),
        Some("verin-kernel")
    );
    assert_eq!(graph.package_of(Path::new("/w/README.md")), None);
}
