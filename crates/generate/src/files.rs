use std::collections::BTreeSet;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

/// One generated file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputFile {
    /// Relative to the repository root, with `/` separators.
    pub path: String,
    pub contents: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Rewrite files whose content changed and remove stale ones.
    Write,
    /// Change nothing; report what `Write` would do.
    Check,
}

/// What [`synchronize`] did, or (in [`Mode::Check`]) would do.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Report {
    /// Files written because they were missing or their content differed.
    pub changed: Vec<String>,
    /// Files in generated directories that the generator no longer
    /// produces.
    pub stale: Vec<String>,
    /// How many files already had the right content (and were not touched,
    /// so they keep their modification times).
    pub unchanged: usize,
}

impl Report {
    /// Whether the files on disk match the generated output.
    pub fn is_clean(&self) -> bool {
        self.changed.is_empty() && self.stale.is_empty()
    }
}

/// Directories the generator owns: every file directly in them is
/// generated, and any file it no longer produces is stale.
pub const GENERATED_DIRECTORIES: &[&str] = &[
    "docs/reference/operations",
    "crates/c/tests/c/reachability",
    "tests/python/reachability",
    "crates/verin/tests/verin/reachability",
    "crates/api/src/generated",
    "crates/elementary-functions/src/generated",
    "crates/printing/src/code/generated",
    "crates/python/src/generated",
    "crates/session/src/generated",
    "crates/python/python/verin/_operations",
    "crates/python/python/verin/special",
    "crates/python/python/verin/number_theory",
    "crates/c/src/generated",
    "crates/c/include",
    "crates/c/include/verin",
];

/// Brings the files under `root` in line with `files`, rewriting only
/// files whose content differs.
pub fn synchronize(root: &Path, files: &[OutputFile], mode: Mode) -> io::Result<Report> {
    let mut report = Report::default();
    let mut produced = BTreeSet::new();
    for file in files {
        debug_assert!(
            GENERATED_DIRECTORIES
                .iter()
                .any(|directory| file.path.starts_with(&format!("{directory}/"))),
            "{} is outside the generated directories",
            file.path
        );
        produced.insert(file.path.as_str());
        let path = join(root, &file.path);
        let current = match fs::read(&path) {
            Ok(bytes) => Some(bytes),
            Err(error) if error.kind() == io::ErrorKind::NotFound => None,
            Err(error) => return Err(error),
        };
        if current.as_deref() == Some(file.contents.as_bytes()) {
            report.unchanged += 1;
            continue;
        }
        if mode == Mode::Write {
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent)?;
            }
            fs::write(&path, &file.contents)?;
        }
        report.changed.push(file.path.clone());
    }
    for directory in GENERATED_DIRECTORIES {
        let entries = match fs::read_dir(join(root, directory)) {
            Ok(entries) => entries,
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(error) => return Err(error),
        };
        let mut names = Vec::new();
        for entry in entries {
            let entry = entry?;
            let name = entry.file_name().to_string_lossy().into_owned();
            // Generated directories are flat. Subdirectories (`__pycache__`)
            // and hidden files (`.DS_Store`) belong to other tools.
            if !name.starts_with('.') && !entry.file_type()?.is_dir() {
                names.push(name);
            }
        }
        names.sort();
        for name in names {
            let relative = format!("{directory}/{name}");
            if produced.contains(relative.as_str()) {
                continue;
            }
            if mode == Mode::Write {
                fs::remove_file(join(root, &relative))?;
            }
            report.stale.push(relative);
        }
    }
    Ok(report)
}

fn join(root: &Path, relative: &str) -> PathBuf {
    relative
        .split('/')
        .fold(root.to_path_buf(), |path, part| path.join(part))
}
