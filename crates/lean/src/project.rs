//! The Lean project claims are checked in: a Lean project with Cedar's Lean
//! library and Mathlib built (this repository's `lean/`, after
//! `lake build`). Found once through `lake env`, then Lean runs directly.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::LeanError;
use crate::hash::{Hasher, hex};

/// Names the Lean project to check claims in (proposed name).
pub const PROJECT_VARIABLE: &str = "CEDAR_LEAN_PROJECT";

/// A built Lean project, ready to check files in.
#[derive(Clone, Debug)]
pub struct LeanProject {
    /// The project folder (with `lakefile.lean`).
    pub root: PathBuf,
    /// The `lean` executable of the project's toolchain.
    pub(crate) lean: PathBuf,
    /// Where Lean finds the project's and its packages' compiled modules.
    pub(crate) lean_path: OsString,
    /// Identifies everything a verdict depends on besides the claim: the
    /// Lean commit, the package versions (`lake-manifest.json`), and the
    /// source of the project's own library.
    pub(crate) identity: String,
}

impl LeanProject {
    /// The project named by `CEDAR_LEAN_PROJECT`, or `None` when it is not
    /// set. An error when it is set but unusable.
    pub fn from_environment() -> Result<Option<LeanProject>, LeanError> {
        match std::env::var_os(PROJECT_VARIABLE) {
            Some(path) if !path.is_empty() => LeanProject::at(Path::new(&path)).map(Some),
            _ => Ok(None),
        }
    }

    /// The project at `root`. Refuses a project whose Mathlib is not built:
    /// `lake` would download and build it (several gigabytes, hours).
    pub fn at(root: &Path) -> Result<LeanProject, LeanError> {
        if !root.join("lakefile.lean").is_file() && !root.join("lakefile.toml").is_file() {
            return Err(LeanError(format!(
                "{} is not a Lean project (no lakefile); set {PROJECT_VARIABLE} to Cedar's `lean/` folder after `lake build`",
                root.display()
            )));
        }
        if !root.join(".lake/packages/mathlib/.lake/build").is_dir() {
            return Err(LeanError(format!(
                "the Lean project {} has no built Mathlib; run `lake build` in it first",
                root.display()
            )));
        }
        let output = Command::new("lake")
            .arg("env")
            .current_dir(root)
            .output()
            .map_err(|error| {
                LeanError(format!(
                    "could not run `lake` ({error}); install Lean with elan (https://lean-lang.org/install) and put it on PATH"
                ))
            })?;
        if !output.status.success() {
            return Err(LeanError(format!(
                "`lake env` failed in {}: {}",
                root.display(),
                String::from_utf8_lossy(&output.stderr)
            )));
        }
        let environment = String::from_utf8_lossy(&output.stdout);
        let variable = |name: &str| {
            environment
                .lines()
                .find_map(|line| line.strip_prefix(name)?.strip_prefix('='))
                .map(str::to_string)
        };
        let (Some(lean), Some(lean_path)) = (variable("LEAN"), variable("LEAN_PATH")) else {
            return Err(LeanError(
                "`lake env` did not name the Lean executable and module path".into(),
            ));
        };
        let mut hasher = Hasher::new();
        hasher.text(&variable("LEAN_GITHASH").unwrap_or_default());
        for file in ["lean-toolchain", "lake-manifest.json"] {
            hasher.bytes(&std::fs::read(root.join(file)).unwrap_or_default());
        }
        let mut sources = Vec::new();
        collect_sources(&root.join("Cedar"), &mut sources);
        sources.sort();
        for source in &sources {
            let relative = source.strip_prefix(root).unwrap_or(source);
            hasher.text(&relative.to_string_lossy());
            hasher.bytes(&std::fs::read(source).unwrap_or_default());
        }
        Ok(LeanProject {
            root: root.to_path_buf(),
            lean: PathBuf::from(lean),
            lean_path: OsString::from(lean_path),
            identity: hex(hasher.finish()),
        })
    }
}

/// Every `.lean` file below `folder`.
fn collect_sources(folder: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(folder) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_sources(&path, out);
        } else if path.extension().is_some_and(|e| e == "lean") {
            out.push(path);
        }
    }
}
