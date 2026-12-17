//! The machine and repository the runner is in: machine key, branch,
//! changed files, and where baselines live.

use std::path::{Path, PathBuf};
use std::process::Command;

use crate::baselines::BaselineStore;

fn command_output(program: &str, arguments: &[&str]) -> Option<String> {
    let output = Command::new(program).args(arguments).output().ok()?;
    output
        .status
        .success()
        .then(|| String::from_utf8_lossy(&output.stdout).trim().to_string())
}

/// A key for this machine's baselines: host name, operating system, and
/// architecture, reduced to file-name-safe characters.
pub fn machine_key() -> String {
    let host = command_output("hostname", &[]).unwrap_or_else(|| "machine".to_string());
    let host = host.split('.').next().unwrap_or("machine");
    let raw = format!("{host}-{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    raw.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c
            } else {
                '-'
            }
        })
        .collect()
}

/// The current branch, if on one.
pub fn current_branch() -> Option<String> {
    command_output("git", &["rev-parse", "--abbrev-ref", "HEAD"]).filter(|branch| branch != "HEAD")
}

/// Files changed since the merge base with `base`, including uncommitted
/// and untracked files, as absolute paths.
pub fn changed_files(workspace_root: &Path, base: &str) -> Result<Vec<PathBuf>, String> {
    let merge_base = command_output("git", &["merge-base", base, "HEAD"])
        .ok_or_else(|| format!("cannot find the merge base of {base} and HEAD"))?;
    let top = command_output("git", &["rev-parse", "--show-toplevel"])
        .map(PathBuf::from)
        .unwrap_or_else(|| workspace_root.to_path_buf());
    let mut files = Vec::new();
    for arguments in [
        vec!["diff", "--name-only", merge_base.as_str()],
        vec!["ls-files", "--others", "--exclude-standard"],
    ] {
        let listed = command_output("git", &arguments).ok_or("git diff failed")?;
        files.extend(
            listed
                .lines()
                .filter(|line| !line.is_empty())
                .map(|line| top.join(line)),
        );
    }
    Ok(files)
}

/// Where this machine's baselines live: the git common directory (shared
/// by all worktrees, never committed), else the target directory.
pub fn baselines_path(target_directory: &Path, machine: &str) -> PathBuf {
    let directory = command_output(
        "git",
        &["rev-parse", "--path-format=absolute", "--git-common-dir"],
    )
    .map(|common| PathBuf::from(common).join("cedar-test-baselines"))
    .unwrap_or_else(|| target_directory.join("test-runner").join("baselines"));
    directory.join(format!("{machine}.json"))
}

pub fn load_baselines(path: &Path, machine: &str) -> BaselineStore {
    std::fs::read_to_string(path)
        .ok()
        .and_then(|text| serde_json::from_str(&text).ok())
        .and_then(|value| BaselineStore::from_json(&value))
        .unwrap_or_else(|| BaselineStore::new(machine))
}

/// Writes atomically (temporary file, then rename), so concurrent lanes
/// never see a half-written file; the last writer wins.
pub fn save_baselines(path: &Path, store: &BaselineStore) -> Result<(), String> {
    if let Some(directory) = path.parent() {
        std::fs::create_dir_all(directory).map_err(|error| error.to_string())?;
    }
    let temporary = path.with_extension(format!("json.{}", std::process::id()));
    let text = serde_json::to_string_pretty(&store.to_json()).map_err(|error| error.to_string())?;
    std::fs::write(&temporary, text).map_err(|error| error.to_string())?;
    std::fs::rename(&temporary, path).map_err(|error| error.to_string())
}

/// The Rust sysroot's library directory (for dynamically linked std).
pub fn sysroot_library() -> Option<PathBuf> {
    command_output("rustc", &["--print", "sysroot"])
        .map(|sysroot| PathBuf::from(sysroot).join("lib"))
}
