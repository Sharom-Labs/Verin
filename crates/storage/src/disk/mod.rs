//! The on-disk store: one file per entry in 256 shard directories.
//!
//! Chosen for robustness under concurrent processes and crashes, with no
//! dependency:
//!
//! - **Atomic writes.** An entry is written to a temporary file in its
//!   shard, then renamed over the entry's name. Readers see the old file,
//!   the new file, or none, never a mix; two processes writing the same key
//!   write equal results, and the last rename wins.
//! - **No shared index** to corrupt or lock: the file name is the key.
//! - **Damage is a miss.** Every entry carries a checksum; a torn or
//!   damaged file (a crash between data and rename reaching the disk, bit
//!   rot) fails it, is deleted, and the call is recomputed.
//! - **Eviction** by least-recent use: a hit sets the file's modification
//!   time from the cache's clock, and a sweep deletes the oldest entries
//!   until the total is under nine tenths of the cap. Each process sweeps
//!   after writing a sixteenth of the cap, so the cap is exceeded by at most
//!   that much per writing process. Temporary files older than an hour (a
//!   crashed writer's) are deleted by sweeps.
//!
//! - **Misses are nearly free:** an in-memory listing of each shard (see
//!   `filter.rs`) answers most misses without touching the file system.
//!
//! Nothing is synced to disk explicitly: after a power loss an entry may be
//! missing or damaged, and either is only a miss.

mod filter;
mod layout;
mod sweep;

use std::fs;
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::clock::WallClock;

pub(crate) use layout::entries_directory;
pub use sweep::SweepReport;

pub(crate) struct DiskStore {
    root: PathBuf,
    size_limit: u64,
    clock: WallClock,
    /// Bytes this process wrote since its last sweep.
    written: AtomicU64,
    filter: filter::Filter,
}

/// Makes temporary names unique within the process (with the process
/// identifier, across processes), even for two stores on one folder.
static TEMPORARY_COUNTER: AtomicU64 = AtomicU64::new(0);

impl DiskStore {
    /// Opens (creating if needed) the store under `folder`, after checking
    /// that a file can be written there.
    pub(crate) fn open(folder: &Path, size_limit: u64, clock: WallClock) -> Result<Self, String> {
        let root = entries_directory(folder);
        fs::create_dir_all(&root)
            .map_err(|error| format!("cannot create {}: {error}", root.display()))?;
        let store = DiskStore {
            root,
            size_limit,
            clock,
            written: AtomicU64::new(0),
            filter: filter::Filter::new(),
        };
        let counter = TEMPORARY_COUNTER.fetch_add(1, Ordering::Relaxed);
        let probe = layout::temporary_path(&store.root, 0, counter);
        fs::create_dir_all(layout::shard(&store.root, 0))
            .and_then(|()| fs::write(&probe, b"probe"))
            .and_then(|()| fs::remove_file(&probe))
            .map_err(|error| format!("cannot write in {}: {error}", store.root.display()))?;
        Ok(store)
    }

    pub(crate) fn root(&self) -> &Path {
        &self.root
    }

    pub(crate) fn size_limit(&self) -> u64 {
        self.size_limit
    }

    /// The entry's bytes, or `None` if there is none (or it cannot be read).
    pub(crate) fn read(&self, key: u128) -> Option<Vec<u8>> {
        if !self.filter.may_contain(&self.root, key, self.clock.now()) {
            return None;
        }
        fs::read(layout::entry_path(&self.root, key)).ok()
    }

    /// Writes an entry atomically. Entries larger than a quarter of the
    /// cap are not kept. A sweep this write starts polls `stop` (the
    /// call's cancellation).
    pub(crate) fn write(
        &self,
        key: u128,
        bytes: &[u8],
        stop: &dyn Fn() -> bool,
    ) -> Result<(), String> {
        let length = bytes.len() as u64;
        if length > self.size_limit / 4 {
            return Err(format!(
                "an entry of {length} bytes is over a quarter of the cache's size limit"
            ));
        }
        let shard = layout::shard(&self.root, key);
        let counter = TEMPORARY_COUNTER.fetch_add(1, Ordering::Relaxed);
        let temporary = layout::temporary_path(&self.root, key, counter);
        let result = self
            .write_new(&temporary, bytes)
            .or_else(|error| match error.kind() {
                // A sweep or a person removed the shard: recreate it once.
                ErrorKind::NotFound => {
                    fs::create_dir_all(&shard).and_then(|()| self.write_new(&temporary, bytes))
                }
                _ => Err(error),
            })
            .and_then(|()| fs::rename(&temporary, layout::entry_path(&self.root, key)));
        if let Err(error) = result {
            let _ = fs::remove_file(&temporary);
            return Err(format!("cannot write a cache entry: {error}"));
        }
        self.filter.insert(key);
        let written = self.written.fetch_add(length, Ordering::Relaxed) + length;
        if written >= self.size_limit / 16 {
            self.written.store(0, Ordering::Relaxed);
            self.sweep(stop);
        }
        Ok(())
    }

    /// Writes a new file whose modification time (its last use, for
    /// eviction) comes from the cache's clock.
    fn write_new(&self, path: &Path, bytes: &[u8]) -> std::io::Result<()> {
        let mut file = fs::File::create(path)?;
        file.write_all(bytes)?;
        file.set_modified(self.clock.now())
    }

    /// Marks an entry as just used, for eviction order. Best effort.
    pub(crate) fn touch(&self, key: u128) {
        let path = layout::entry_path(&self.root, key);
        if let Ok(file) = fs::File::options().write(true).open(path) {
            let _ = file.set_modified(self.clock.now());
        }
    }

    /// Deletes an entry (damaged, or found at the wrong name). Best effort.
    pub(crate) fn remove(&self, key: u128) {
        self.filter.remove(key);
        let _ = fs::remove_file(layout::entry_path(&self.root, key));
    }

    /// Deletes abandoned temporary files and, if the entries exceed the cap,
    /// the least recently used ones. `stop` is polled between files; a
    /// stopped sweep leaves a consistent store.
    pub(crate) fn sweep(&self, stop: &dyn Fn() -> bool) -> SweepReport {
        sweep::sweep(self, stop)
    }
}
