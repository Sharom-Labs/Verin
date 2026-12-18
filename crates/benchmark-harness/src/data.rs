//! Data files of non-redistributable sources, read from a local checkout
//! named by an environment variable: the repository stores only their
//! paths. `VERIN_SYMPY_BENCHMARKS` names a checkout of sympy_benchmarks at
//! the workloads' revision.

use std::path::PathBuf;

use crate::definitions::Workload;

/// The environment variable naming the sympy_benchmarks checkout.
pub const SYMPY_BENCHMARKS: &str = "VERIN_SYMPY_BENCHMARKS";

/// The path of `relative` in the sympy_benchmarks checkout, if it is
/// configured and the file exists.
pub fn sympy_benchmarks_file(relative: &str) -> Option<PathBuf> {
    let root = std::env::var_os(SYMPY_BENCHMARKS)?;
    let path = PathBuf::from(root).join(relative);
    path.is_file().then_some(path)
}

/// Reads `relative` from the sympy_benchmarks checkout.
pub fn read_sympy_benchmarks_file(relative: &str) -> Result<String, String> {
    let path = sympy_benchmarks_file(relative).ok_or_else(|| {
        format!("{relative} needs {SYMPY_BENCHMARKS} (a sympy_benchmarks checkout)")
    })?;
    std::fs::read_to_string(&path).map_err(|error| format!("{}: {error}", path.display()))
}

/// The workloads whose data files are available; the others are named on
/// standard error and skipped.
pub fn available(workloads: Vec<&Workload>) -> Vec<&Workload> {
    let (kept, skipped): (Vec<&Workload>, Vec<&Workload>) =
        workloads
            .into_iter()
            .partition(|workload| match &workload.data {
                Some(relative) => sympy_benchmarks_file(relative).is_some(),
                None => true,
            });
    if !skipped.is_empty() {
        eprintln!(
            "verin-benchmarks: skipping {} workloads whose data needs {SYMPY_BENCHMARKS} (a sympy_benchmarks checkout)",
            skipped.len()
        );
    }
    kept
}
