//! The in-memory filter that makes misses nearly free: each shard's
//! directory is listed at its first lookup, and lookups of keys not listed
//! skip the file system. A listing is refreshed after ten seconds on the
//! cache's clock, so entries other processes write are found soon after;
//! until then they are only missed (recomputed), never wrong.

use std::collections::HashSet;
use std::fs;
use std::path::Path;
use std::sync::Mutex;
use std::time::{Duration, SystemTime};

use super::layout::{ENTRY_EXTENSION, parse_entry_name, shard};
use crate::cache::lock;

const LIFETIME: Duration = Duration::from_secs(10);

struct Listing {
    keys: HashSet<u128>,
    listed_at: SystemTime,
}

pub(crate) struct Filter {
    shards: Vec<Mutex<Option<Listing>>>,
}

fn shard_of(key: u128) -> usize {
    (key >> 120) as usize
}

impl Filter {
    pub(crate) fn new() -> Filter {
        Filter {
            shards: (0..256).map(|_| Mutex::new(None)).collect(),
        }
    }

    /// Whether the entry may exist (listing the shard if needed).
    pub(crate) fn may_contain(&self, root: &Path, key: u128, now: SystemTime) -> bool {
        let mut slot = lock(&self.shards[shard_of(key)]);
        let fresh = slot.as_ref().is_some_and(|listing| {
            now.duration_since(listing.listed_at)
                .is_ok_and(|age| age < LIFETIME)
        });
        if !fresh {
            *slot = Some(Listing {
                keys: list(&shard(root, key)),
                listed_at: now,
            });
        }
        slot.as_ref()
            .is_some_and(|listing| listing.keys.contains(&key))
    }

    pub(crate) fn insert(&self, key: u128) {
        if let Some(listing) = lock(&self.shards[shard_of(key)]).as_mut() {
            listing.keys.insert(key);
        }
    }

    pub(crate) fn remove(&self, key: u128) {
        if let Some(listing) = lock(&self.shards[shard_of(key)]).as_mut() {
            listing.keys.remove(&key);
        }
    }
}

fn list(directory: &Path) -> HashSet<u128> {
    let Ok(files) = fs::read_dir(directory) else {
        return HashSet::new();
    };
    files
        .flatten()
        .filter_map(|file| {
            let name = file.file_name();
            let name = name.to_str()?;
            let stem = name.strip_suffix(ENTRY_EXTENSION)?.strip_suffix('.')?;
            parse_entry_name(stem)
        })
        .collect()
}
