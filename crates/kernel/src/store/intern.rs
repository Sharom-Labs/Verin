use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::{RwLock, RwLockReadGuard, RwLockWriteGuard};

/// Number of independently locked shards; a power of two.
const SHARDS: usize = 16;

/// Keys are already well-mixed 64-bit hashes, so the map uses them as is.
#[derive(Default)]
struct PassThrough(u64);

impl Hasher for PassThrough {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = (self.0 << 8) | u64::from(byte);
        }
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = value;
    }
}

/// Arena indices whose nodes share a 64-bit hash (almost always one).
enum Bucket {
    One(u32),
    Many(Vec<u32>),
}

type Shard = HashMap<u64, Bucket, BuildHasherDefault<PassThrough>>;

/// Maps node hashes to arena indices. The table never stores nodes: callers
/// compare candidates against the arena, so each node is stored once.
///
/// Lookup and insertion for one hash happen under that hash's shard lock,
/// which is what makes interning one-result across threads.
pub(crate) struct InternTable {
    shards: [RwLock<Shard>; SHARDS],
}

impl InternTable {
    pub(crate) fn new() -> InternTable {
        InternTable {
            shards: std::array::from_fn(|_| RwLock::new(Shard::default())),
        }
    }

    fn shard_lock(&self, key: u64) -> &RwLock<Shard> {
        // Middle bits: the map itself uses the low bits and the top seven.
        &self.shards[(key >> 32) as usize % SHARDS]
    }

    // A panic while holding a lock cannot leave a shard half-updated (each
    // update is one map operation), so poisoning is ignored.

    fn read(&self, key: u64) -> RwLockReadGuard<'_, Shard> {
        self.shard_lock(key)
            .read()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn shard(&self, key: u64) -> RwLockWriteGuard<'_, Shard> {
        self.shard_lock(key)
            .write()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// The index whose entry `matches`, among those stored under `key`.
    /// Lookups share the shard; only insertion takes it exclusively.
    pub(crate) fn find(&self, key: u64, matches: impl Fn(u32) -> bool) -> Option<u32> {
        let shard = self.read(key);
        find_in(shard.get(&key)?, &matches)
    }

    /// Searches and publishes under a single shard lock. `insert` must not
    /// call back into the intern table.
    pub(crate) fn find_or_insert<E>(
        &self,
        key: u64,
        matches: impl Fn(u32) -> bool,
        insert: impl FnOnce() -> Result<u32, E>,
    ) -> Result<u32, E> {
        use std::collections::hash_map::Entry;
        match self.shard(key).entry(key) {
            Entry::Vacant(entry) => {
                let index = insert()?;
                entry.insert(Bucket::One(index));
                Ok(index)
            }
            Entry::Occupied(mut entry) => {
                if let Some(found) = find_in(entry.get(), &matches) {
                    return Ok(found);
                }
                let index = insert()?;
                match entry.get_mut() {
                    bucket @ Bucket::One(_) => {
                        let Bucket::One(existing) = *bucket else {
                            unreachable!()
                        };
                        *bucket = Bucket::Many(vec![existing, index]);
                    }
                    Bucket::Many(indices) => indices.push(index),
                }
                Ok(index)
            }
        }
    }

    /// The matching index, or a vacant entry that keeps the shard locked
    /// until the caller stores the node and records its index.
    pub(crate) fn entry(&self, key: u64, matches: impl Fn(u32) -> bool) -> Entry<'_> {
        let shard = self.shard(key);
        let shared = match shard.get(&key) {
            None => false,
            Some(bucket) => match find_in(bucket, &matches) {
                Some(found) => return Entry::Found(found),
                None => true,
            },
        };
        Entry::Vacant(VacantEntry { shard, key, shared })
    }
}

pub(crate) enum Entry<'t> {
    Found(u32),
    Vacant(VacantEntry<'t>),
}

pub(crate) struct VacantEntry<'t> {
    shard: RwLockWriteGuard<'t, Shard>,
    key: u64,
    /// Other nodes are stored under the same key (almost never).
    shared: bool,
}

impl VacantEntry<'_> {
    pub(crate) fn insert(mut self, index: u32) {
        if !self.shared {
            self.shard.insert(self.key, Bucket::One(index));
            return;
        }
        match self.shard.get_mut(&self.key) {
            None => {
                self.shard.insert(self.key, Bucket::One(index));
            }
            Some(bucket) => match bucket {
                Bucket::One(existing) => *bucket = Bucket::Many(vec![*existing, index]),
                Bucket::Many(indices) => indices.push(index),
            },
        }
    }
}

fn find_in(bucket: &Bucket, matches: &impl Fn(u32) -> bool) -> Option<u32> {
    match bucket {
        Bucket::One(index) => matches(*index).then_some(*index),
        Bucket::Many(indices) => indices.iter().copied().find(|&index| matches(index)),
    }
}
