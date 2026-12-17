//! Choosing which crates' tests to run for a change.
//!
//! A change selects the crates whose files changed, then everything that
//! depends on them: compile-time dependents now, and behavioral dependents
//! (crates that reach a changed operation through `ctx`, found from the
//! declarations) once [`BehavioralDependents`] has a real implementation.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use serde_json::Value;

/// Workspace crates and their dependencies (normal, dev, and build).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PackageGraph {
    /// Package name → its directory (absolute, or relative to the
    /// workspace root, matching the changed paths).
    pub directories: BTreeMap<String, PathBuf>,
    /// Package name → names of the workspace packages it depends on.
    pub dependencies: BTreeMap<String, BTreeSet<String>>,
}

impl PackageGraph {
    /// Builds the graph from `cargo metadata --format-version 1` output,
    /// keeping workspace members only.
    pub fn from_metadata(metadata: &Value) -> Option<PackageGraph> {
        let members: BTreeSet<&str> = metadata
            .get("workspace_members")?
            .as_array()?
            .iter()
            .filter_map(Value::as_str)
            .collect();
        let mut names = BTreeMap::new();
        let mut graph = PackageGraph::default();
        for package in metadata.get("packages")?.as_array()? {
            let id = package.get("id")?.as_str()?;
            if !members.contains(id) {
                continue;
            }
            let name = package.get("name")?.as_str()?.to_string();
            let manifest = PathBuf::from(package.get("manifest_path")?.as_str()?);
            graph
                .directories
                .insert(name.clone(), manifest.parent()?.to_path_buf());
            graph.dependencies.insert(name.clone(), BTreeSet::new());
            names.insert(id.to_string(), name);
        }
        for node in metadata.get("resolve")?.get("nodes")?.as_array()? {
            let Some(name) = node
                .get("id")
                .and_then(Value::as_str)
                .and_then(|id| names.get(id))
            else {
                continue;
            };
            let dependencies: BTreeSet<String> = node
                .get("deps")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(|dep| names.get(dep.get("pkg")?.as_str()?).cloned())
                .collect();
            graph.dependencies.insert(name.clone(), dependencies);
        }
        Some(graph)
    }

    /// The package owning `path` (the deepest package directory containing it).
    pub fn package_of(&self, path: &Path) -> Option<&str> {
        self.directories
            .iter()
            .filter(|(_, directory)| path.starts_with(directory))
            .max_by_key(|(_, directory)| directory.components().count())
            .map(|(name, _)| name.as_str())
    }

    /// Every package that depends on one in `changed`, directly or not.
    pub fn compile_dependents(&self, changed: &BTreeSet<String>) -> BTreeSet<String> {
        let mut selected = changed.clone();
        loop {
            let before = selected.len();
            for (package, dependencies) in &self.dependencies {
                if !dependencies.is_disjoint(&selected) {
                    selected.insert(package.clone());
                }
            }
            if selected.len() == before {
                return selected;
            }
        }
    }
}

/// Crates whose behavior can change without recompiling, because they reach
/// a changed crate's operations through `ctx` dispatch.
///
/// Extension point: an implementation will read the declarations (which
/// crate implements each operation) and the `ctx` calls in each crate's
/// source. Until then [`NoBehavioralDependents`] adds nothing.
pub trait BehavioralDependents {
    fn dependents(&self, changed: &BTreeSet<String>) -> BTreeSet<String>;
}

/// The placeholder: no behavioral dependents known yet.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoBehavioralDependents;

impl BehavioralDependents for NoBehavioralDependents {
    fn dependents(&self, _changed: &BTreeSet<String>) -> BTreeSet<String> {
        BTreeSet::new()
    }
}

/// What a change selects.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Selection {
    /// Packages with changed files.
    pub changed: BTreeSet<String>,
    /// Packages whose tests run.
    pub selected: BTreeSet<String>,
    /// A workspace-wide file changed (root manifest, lockfile, toolchain,
    /// cargo configuration), so everything runs.
    pub everything: bool,
}

/// Files outside any package that affect every build.
pub fn affects_everything(path: &Path, workspace_root: &Path) -> bool {
    let relative = path.strip_prefix(workspace_root).unwrap_or(path);
    let first = relative
        .components()
        .next()
        .map(|c| c.as_os_str().to_string_lossy().into_owned());
    matches!(
        first.as_deref(),
        Some("Cargo.toml" | "Cargo.lock" | "rust-toolchain" | "rust-toolchain.toml" | ".cargo")
    )
}

/// Selects packages for `changed_files` (paths comparable with the
/// graph's directories).
pub fn select(
    graph: &PackageGraph,
    workspace_root: &Path,
    changed_files: &[PathBuf],
    behavioral: &dyn BehavioralDependents,
) -> Selection {
    let mut selection = Selection::default();
    for file in changed_files {
        if let Some(package) = graph.package_of(file) {
            selection.changed.insert(package.to_string());
        } else if affects_everything(file, workspace_root) {
            selection.everything = true;
        }
    }
    if selection.everything {
        selection.selected = graph.directories.keys().cloned().collect();
        return selection;
    }
    let mut selected = selection.changed.clone();
    loop {
        let mut grown = graph.compile_dependents(&selected);
        grown.extend(behavioral.dependents(&grown));
        if grown == selected {
            break;
        }
        selected = grown;
    }
    selection.selected = selected;
    selection
}
