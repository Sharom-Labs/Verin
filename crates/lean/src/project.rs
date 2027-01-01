//! The Lean project claims are checked in: a Lean project with Verin's Lean
//! library and Mathlib built (this repository's `lean/`, after
//! `lake build`). Found once through `lake env`, then Lean runs directly.
//!
//! Lean loads the compiled `.olean` files, not the sources the project's
//! identity hashes, so a project whose build is out of date is refused:
//! a stale build would certify against old theorems and file its verdicts
//! under the new sources' identity.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;

use crate::LeanError;
use crate::hash::{Hasher, hex};

/// Names the Lean project to check claims in (proposed name).
pub const PROJECT_VARIABLE: &str = "VERIN_LEAN_PROJECT";

/// The local OSR fork used by the optional Rubi proof project.
pub const OSR_VARIABLE: &str = "VERIN_OSR_LEAN";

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
    /// Lean commit, the package versions (`lake-manifest.json`), the Lake
    /// configuration, and the source of the project's own library
    /// (`Verin.lean` and everything below `Verin/`), whose build is current.
    pub(crate) identity: String,
    pub(crate) osr_replay: bool,
}

impl LeanProject {
    /// The project named by `VERIN_LEAN_PROJECT`, or `None` when it is not
    /// set. An error when it is set but unusable.
    pub fn from_environment() -> Result<Option<LeanProject>, LeanError> {
        match std::env::var_os(PROJECT_VARIABLE) {
            Some(path) if !path.is_empty() => LeanProject::at(Path::new(&path)).map(Some),
            _ => Ok(None),
        }
    }

    /// The project at `root`. Refuses a project whose Mathlib is not built:
    /// `lake` would download and build it (several gigabytes, hours). Also
    /// refuses one whose build is not up to date with its sources (`lake
    /// build --no-build` fails), since Lean would check claims against the
    /// stale build.
    pub fn at(root: &Path) -> Result<LeanProject, LeanError> {
        if !root.join("lakefile.lean").is_file() && !root.join("lakefile.toml").is_file() {
            return Err(LeanError(format!(
                "{} is not a Lean project (no lakefile); set {PROJECT_VARIABLE} to Verin's `lean/` folder after `lake build`",
                root.display()
            )));
        }
        if !root.join(".lake/packages/mathlib/.lake/build").is_dir() {
            return Err(LeanError(format!(
                "the Lean project {} has no built Mathlib; run `lake build` in it first",
                root.display()
            )));
        }
        let osr = replay_dependency(root)?;
        let sources = match &osr {
            Some((_, revision)) => format!(
                "{}:{}:{revision}",
                source_hash(root),
                source_hash(&root.join("../lean"))
            ),
            None => source_hash(root),
        };
        // The replay project's own target imports only part of Verin's
        // library, while its claims may import any module of it.
        let targets: &[&str] = match &osr {
            Some(_) => &["@verin_osr_replay", "@verin"],
            None => &[],
        };
        let mut built = build_stamp(root);
        if let Some((rules, _)) = &osr {
            for library in [&root.join("../lean"), rules] {
                built.push_str(&build_stamp(library));
            }
        }
        let stamp = (root.to_path_buf(), sources.clone(), built);
        // The freshness check (about 3 s on Verin's project, mostly Lake
        // reading Mathlib's traces) runs beside `lake env` (about 1.5 s),
        // once per process for the same sources and build outputs.
        let freshness = if CURRENT.lock().is_ok_and(|current| current.contains(&stamp)) {
            None
        } else {
            Some(
                Command::new("lake")
                    .args(["build", "--no-build", "-q"])
                    .args(targets)
                    .current_dir(root)
                    .stdin(Stdio::null())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()
                    .map_err(cannot_run_lake)?,
            )
        };
        let output = Command::new("lake")
            .arg("env")
            .current_dir(root)
            .output()
            .map_err(cannot_run_lake);
        if let Some(child) = freshness {
            let checked = child.wait_with_output().map_err(cannot_run_lake)?;
            if !checked.status.success() {
                return Err(LeanError(format!(
                    "the Lean project {} is not built up to date with its sources (`lake build \
                     --no-build` failed), so Lean would check claims against a stale build; \
                     run `{}` in it first:\n{}{}",
                    root.display(),
                    ["lake build"]
                        .iter()
                        .chain(targets)
                        .copied()
                        .collect::<Vec<_>>()
                        .join(" "),
                    String::from_utf8_lossy(&checked.stdout),
                    String::from_utf8_lossy(&checked.stderr)
                )));
            }
            if let Ok(mut current) = CURRENT.lock() {
                current.push(stamp);
            }
        }
        let output = output?;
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
        if let Some((osr, _)) = &osr {
            let library = osr
                .join(".lake/build/lib/lean")
                .canonicalize()
                .map_err(|e| LeanError(format!("OSR Lean build is unavailable: {e}")))?;
            if !std::env::split_paths(&OsString::from(&lean_path))
                .any(|p| p.canonicalize().is_ok_and(|p| p == library))
            {
                return Err(LeanError(format!(
                    "the Lake manifest does not use {OSR_VARIABLE}; refresh the opt-in project"
                )));
            }
        }
        let mut hasher = Hasher::new();
        hasher.text(&variable("LEAN_GITHASH").unwrap_or_default());
        hasher.text(&sources);
        Ok(LeanProject {
            root: root.to_path_buf(),
            lean: PathBuf::from(lean),
            lean_path: OsString::from(lean_path),
            identity: hex(hasher.finish()),
            osr_replay: osr.is_some(),
        })
    }
}

impl LeanProject {
    /// A project taken as given, without Lake or any check that it is built:
    /// for tests of the checking machinery with a stand-in checker.
    #[doc(hidden)]
    pub fn unchecked(root: &Path, lean_path: OsString, identity: &str) -> LeanProject {
        LeanProject {
            root: root.to_path_buf(),
            lean: PathBuf::from("lean"),
            lean_path,
            identity: identity.to_string(),
            osr_replay: false,
        }
    }
}

/// The opt-in project pins the checked OSR source. Without this check the
/// manifest would identify only its path, so a changed local OSR theorem
/// could inherit verdicts from a different checkout at that path.
fn replay_dependency(root: &Path) -> Result<Option<(PathBuf, String)>, LeanError> {
    let pin = root.join("osr-revision");
    if !pin.is_file() {
        return Ok(None);
    }
    let path = std::env::var_os(OSR_VARIABLE)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .ok_or_else(|| {
            LeanError(format!(
                "set {OSR_VARIABLE} to the local OSR fork for Rubi replay"
            ))
        })?;
    let expected =
        std::fs::read_to_string(pin).map_err(|e| LeanError(format!("cannot read OSR pin: {e}")))?;
    let git = |args: &[&str]| {
        Command::new("git")
            .args(args)
            .current_dir(&path)
            .output()
            .map_err(|e| LeanError(format!("cannot check OSR revision: {e}")))
    };
    let head = git(&["rev-parse", "HEAD"])?;
    let clean = git(&[
        "diff",
        "--quiet",
        "HEAD",
        "--",
        "OSR",
        "OSR.lean",
        "lakefile.lean",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
    ])?;
    let revision = String::from_utf8_lossy(&head.stdout);
    if !head.status.success() || revision.trim() != expected.trim() || !clean.status.success() {
        return Err(LeanError(format!(
            "Rubi replay requires the unmodified OSR sources at {} in {OSR_VARIABLE}",
            expected.trim()
        )));
    }
    Ok(Some((path, revision.trim().to_string())))
}

/// Projects (root, [`source_hash`], [`build_stamp`]; the hashes and stamps
/// of the libraries in other folders included) whose build was found
/// current in this process.
static CURRENT: Mutex<Vec<(PathBuf, String, String)>> = Mutex::new(Vec::new());

fn cannot_run_lake(error: std::io::Error) -> LeanError {
    LeanError(format!(
        "could not run `lake` ({error}); install Lean with elan (https://lean-lang.org/install) and put it on PATH"
    ))
}

/// The project's inputs besides the Lean commit: toolchain, package
/// versions, Lake configuration, and every source of Verin's library.
fn source_hash(root: &Path) -> String {
    let mut hasher = Hasher::new();
    for file in [
        "lean-toolchain",
        "lake-manifest.json",
        "lakefile.lean",
        "lakefile.toml",
        "Verin.lean",
    ] {
        // Absent and empty differ: a configuration file may be either.
        match std::fs::read(root.join(file)) {
            Ok(bytes) => {
                hasher.text(file);
                hasher.bytes(&bytes);
            }
            Err(_) => hasher.text(&format!("{file} absent")),
        }
    }
    let mut sources = Vec::new();
    collect_sources(&root.join("Verin"), &mut sources);
    collect_sources(&root.join("VerinOSR"), &mut sources);
    sources.sort();
    for source in &sources {
        let relative = source.strip_prefix(root).unwrap_or(source);
        hasher.text(&relative.to_string_lossy());
        hasher.bytes(&std::fs::read(source).unwrap_or_default());
    }
    hex(hasher.finish())
}

/// The size and modification time of every Lake trace of the project's own
/// modules: Lake rewrites a module's trace whenever it builds it, so a
/// rebuild (or a checkout of other build outputs) changes the stamp and the
/// freshness check runs again.
fn build_stamp(root: &Path) -> String {
    let mut traces = Vec::new();
    collect_files(&root.join(".lake/build/lib/lean"), "trace", &mut traces);
    traces.sort();
    let mut hasher = Hasher::new();
    for trace in &traces {
        hasher.text(&trace.to_string_lossy());
        if let Ok(metadata) = std::fs::metadata(trace) {
            let modified = metadata
                .modified()
                .ok()
                .and_then(|time| time.duration_since(std::time::UNIX_EPOCH).ok())
                .map_or(0, |time| time.as_nanos());
            hasher.text(&format!("{} {modified}", metadata.len()));
        }
    }
    hex(hasher.finish())
}

/// Every `.lean` file below `folder`.
fn collect_sources(folder: &Path, out: &mut Vec<PathBuf>) {
    collect_files(folder, "lean", out);
}

/// Every file with `extension` below `folder`.
fn collect_files(folder: &Path, extension: &str, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(folder) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_files(&path, extension, out);
        } else if path.extension().is_some_and(|e| e == extension) {
            out.push(path);
        }
    }
}
