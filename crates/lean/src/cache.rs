//! Verdicts on disk, so checking the same claim again is free. One file
//! per claim, `lean-verdicts-v1/<key>.verdict`, keyed by the claim's full
//! text and the project's identity; the file holds both again, and a hit
//! must match them exactly. Written to a temporary file and renamed into
//! place. Only definitive verdicts are stored: Lean ran to the end.

use std::path::{Path, PathBuf};

use crate::claims::{LeanClaim, Verdict};
use crate::hash::{Hasher, hex};

/// The format version of a verdict file.
const VERSION: &str = "verin lean verdict 2";

/// A folder of cached verdicts.
#[derive(Clone, Debug)]
pub struct VerdictCache {
    folder: PathBuf,
}

impl VerdictCache {
    /// The cache below `directory` (a Verin cache folder).
    pub fn in_directory(directory: &Path) -> VerdictCache {
        VerdictCache {
            folder: directory.join("lean-verdicts-v1"),
        }
    }

    /// The cache where Verin's disk cache lives: `VERIN_CACHE_DIRECTORY`,
    /// else the platform cache folder; `None` when `VERIN_CACHE=off` (or
    /// any value other than `on`) or there is no folder. The same
    /// variables as the result cache in `verin-storage`.
    pub fn from_environment() -> Option<VerdictCache> {
        if std::env::var("VERIN_CACHE").is_ok_and(|value| value != "on") {
            return None;
        }
        let variable = |name: &str| std::env::var_os(name).filter(|value| !value.is_empty());
        let directory = if let Some(directory) = variable("VERIN_CACHE_DIRECTORY") {
            PathBuf::from(directory)
        } else if cfg!(windows) {
            PathBuf::from(variable("LOCALAPPDATA")?).join("verin")
        } else if cfg!(target_os = "macos") {
            PathBuf::from(variable("HOME")?).join("Library/Caches/verin")
        } else {
            variable("XDG_CACHE_HOME")
                .map(PathBuf::from)
                .or_else(|| variable("HOME").map(|home| PathBuf::from(home).join(".cache")))?
                .join("verin")
        };
        Some(VerdictCache::in_directory(&directory))
    }

    /// The stored verdict for `claim` in a project with `identity`.
    pub(crate) fn get(&self, identity: &str, claim: &LeanClaim) -> Option<Verdict> {
        let contents = std::fs::read_to_string(self.path(identity, claim)).ok()?;
        let rest = contents.strip_prefix(&entry_header(identity, claim))?;
        let (verdict, reason) = rest.split_once('\n').unwrap_or((rest, ""));
        match verdict {
            "accepted" => Some(Verdict::Accepted),
            "rejected" => Some(Verdict::Rejected(reason.to_string())),
            _ => None,
        }
    }

    /// Stores `verdict`; a failure to write only loses the shortcut.
    pub(crate) fn put(&self, identity: &str, claim: &LeanClaim, verdict: &Verdict) {
        let mut contents = entry_header(identity, claim);
        match verdict {
            Verdict::Accepted => contents.push_str("accepted\n"),
            Verdict::Rejected(reason) => {
                contents.push_str("rejected\n");
                contents.push_str(reason);
            }
        }
        let path = self.path(identity, claim);
        let temporary = path.with_extension(format!("{}.partial", std::process::id()));
        if std::fs::create_dir_all(&self.folder).is_ok()
            && std::fs::write(&temporary, contents).is_ok()
            && std::fs::rename(&temporary, &path).is_err()
        {
            let _ = std::fs::remove_file(&temporary);
        }
    }

    fn path(&self, identity: &str, claim: &LeanClaim) -> PathBuf {
        let mut hasher = Hasher::new();
        hasher.text(&entry_header(identity, claim));
        self.folder
            .join(format!("{}.verdict", hex(hasher.finish())))
    }
}

/// Everything the verdict depends on, written out in full. With the lengths
/// of the statement and the proof, as a line of either can read like the
/// heading between them: otherwise two claims could have one text.
fn entry_header(identity: &str, claim: &LeanClaim) -> String {
    let mut header = format!("{VERSION}\nproject {identity}\n");
    for module in &claim.imports {
        header.push_str(&format!("import {module}\n"));
    }
    header.push_str(&format!(
        "lengths {} {}\nstatement {}\nproof\n{}\nverdict ",
        claim.statement.len(),
        claim.proof.len(),
        claim.statement,
        claim.proof
    ));
    header
}
