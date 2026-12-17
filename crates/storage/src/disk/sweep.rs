//! Eviction: least recently used first, down to nine tenths of the cap.

use std::fs;
use std::path::PathBuf;
use std::time::{Duration, SystemTime};

use super::DiskStore;
use super::layout::{ENTRY_EXTENSION, TEMPORARY_EXTENSION, is_shard_name};

/// A temporary file older than this belongs to a writer that crashed.
const ABANDONED: Duration = Duration::from_secs(3600);

/// What a sweep found and removed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SweepReport {
    /// Entries and their bytes left after the sweep.
    pub entries: u64,
    pub bytes: u64,
    pub evicted: u64,
    pub removed_temporary: u64,
    /// The sweep stopped early (cancelled).
    pub stopped: bool,
}

struct Found {
    used: SystemTime,
    path: PathBuf,
    bytes: u64,
}

pub(super) fn sweep(store: &DiskStore, stop: &dyn Fn() -> bool) -> SweepReport {
    let mut report = SweepReport::default();
    let now = store.clock.now();
    let mut entries = Vec::new();
    let Ok(shards) = fs::read_dir(&store.root) else {
        return report;
    };
    for shard in shards.flatten() {
        if !shard.file_name().to_str().is_some_and(is_shard_name) {
            continue;
        }
        let Ok(files) = fs::read_dir(shard.path()) else {
            continue;
        };
        for file in files.flatten() {
            if stop() {
                report.stopped = true;
                return report;
            }
            let path = file.path();
            let Ok(metadata) = file.metadata() else {
                continue;
            };
            let used = metadata.modified().unwrap_or(SystemTime::UNIX_EPOCH);
            match path.extension().and_then(|e| e.to_str()) {
                Some(ENTRY_EXTENSION) => entries.push(Found {
                    used,
                    path,
                    bytes: metadata.len(),
                }),
                Some(TEMPORARY_EXTENSION) => {
                    let age = now.duration_since(used).unwrap_or(Duration::ZERO);
                    if age >= ABANDONED && fs::remove_file(&path).is_ok() {
                        report.removed_temporary += 1;
                    }
                }
                _ => {}
            }
        }
    }
    let mut total: u64 = entries.iter().map(|found| found.bytes).sum();
    report.entries = entries.len() as u64;
    if total > store.size_limit {
        let target = store.size_limit / 10 * 9;
        // Oldest first; equal times in path order, so sweeps are repeatable.
        entries.sort_by(|a, b| a.used.cmp(&b.used).then_with(|| a.path.cmp(&b.path)));
        for found in &entries {
            if total <= target {
                break;
            }
            if stop() {
                report.stopped = true;
                break;
            }
            if fs::remove_file(&found.path).is_ok() {
                total -= found.bytes;
                report.entries -= 1;
                report.evicted += 1;
            }
        }
    }
    report.bytes = total;
    report
}
