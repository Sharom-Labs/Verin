//! The disk cache shared by every workspace of a process (or of a test).

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use verin_kernel::{Ctx, Registry, Workspace};

use crate::config::{CacheConfig, Refusal};
use crate::disk::{DiskStore, SweepReport};
use crate::entry::verify;
use crate::identity::BuildIdentity;
use crate::status::{CacheStatistics, CacheStatus};
use crate::workspace::WorkspaceCache;

enum Source {
    Environment(Option<&'static str>),
    Fixed(CacheConfig),
}

/// An opened cache folder (or why it could not be opened).
pub(crate) struct Opened {
    pub(crate) store: Result<DiskStore, Refusal>,
    pub(crate) minimum_work: Duration,
    source_stamp: Option<String>,
    /// Identity per registry, by registry identifier.
    identities: Mutex<Vec<(u64, Result<BuildIdentity, String>)>>,
}

impl Opened {
    fn open(source: &Source) -> Opened {
        let config = match source {
            Source::Environment(stamp) => CacheConfig::from_environment().map(|mut config| {
                config.source_stamp = stamp.filter(|s| !s.is_empty()).map(str::to_owned);
                config
            }),
            Source::Fixed(config) => Ok(config.clone()),
        };
        match config {
            Err(refusal) => Opened {
                store: Err(refusal),
                minimum_work: Duration::ZERO,
                source_stamp: None,
                identities: Mutex::new(Vec::new()),
            },
            Ok(config) => Opened {
                store: DiskStore::open(&config.directory, config.size_limit, config.clock)
                    .map_err(Refusal::Unusable),
                minimum_work: config.minimum_work,
                source_stamp: config.source_stamp,
                identities: Mutex::new(Vec::new()),
            },
        }
    }

    pub(crate) fn identity(&self, registry: &Registry) -> Result<BuildIdentity, String> {
        let mut identities = lock(&self.identities);
        if let Some((_, identity)) = identities.iter().find(|(id, _)| *id == registry.id()) {
            return identity.clone();
        }
        let identity = match &self.source_stamp {
            Some(stamp) => Ok(BuildIdentity::new(stamp, registry)),
            None => BuildIdentity::current(registry),
        };
        identities.push((registry.id(), identity.clone()));
        identity
    }
}

/// The disk cache. Workspaces use it through [`attach`](Self::attach);
/// one value is shared by every workspace of a process.
pub struct DiskCache {
    source: Source,
    enabled: AtomicBool,
    opened: Mutex<Option<Arc<Opened>>>,
    hits: AtomicU64,
    misses: AtomicU64,
    writes: AtomicU64,
}

impl DiskCache {
    /// A cache configured by the environment (see [`CacheConfig::from_environment`]),
    /// opened at its first use.
    pub fn from_environment() -> Arc<DiskCache> {
        DiskCache::with_source(Source::Environment(None))
    }

    /// Use a stamp compiled into the host rather than its storage dependency.
    #[doc(hidden)]
    pub fn from_environment_with_source_stamp(stamp: &'static str) -> Arc<DiskCache> {
        DiskCache::with_source(Source::Environment(Some(stamp)))
    }

    /// A cache with this configuration, opened at its first use.
    pub fn new(config: CacheConfig) -> Arc<DiskCache> {
        DiskCache::with_source(Source::Fixed(config))
    }

    fn with_source(source: Source) -> Arc<DiskCache> {
        Arc::new(DiskCache {
            source,
            enabled: AtomicBool::new(true),
            opened: Mutex::new(None),
            hits: AtomicU64::new(0),
            misses: AtomicU64::new(0),
            writes: AtomicU64::new(0),
        })
    }

    /// Attaches this cache to a workspace, so its calls to cacheable
    /// operations are cached. `false` if the workspace already has a cache.
    pub fn attach(self: &Arc<Self>, workspace: &Workspace) -> bool {
        workspace
            .attach_result_cache(Arc::new(WorkspaceCache::new(self.clone())))
            .is_ok()
    }

    /// Turns caching on or off for every workspace using this cache.
    /// Turning it on opens the folder again (re-reading the environment);
    /// the environment's `off` still wins.
    pub fn set_enabled(&self, enabled: bool) {
        if enabled {
            *lock(&self.opened) = None;
        }
        self.enabled.store(enabled, Ordering::SeqCst);
    }

    pub fn is_enabled(&self) -> bool {
        self.enabled.load(Ordering::Relaxed)
    }

    pub(crate) fn opened(&self) -> Arc<Opened> {
        let mut opened = lock(&self.opened);
        opened
            .get_or_insert_with(|| Arc::new(Opened::open(&self.source)))
            .clone()
    }

    /// The opened store and this build's identity, when caching applies.
    pub(crate) fn active(&self, registry: &Registry) -> Option<(Arc<Opened>, BuildIdentity)> {
        if !self.is_enabled() {
            return None;
        }
        let opened = self.opened();
        opened.store.as_ref().ok()?;
        let identity = opened.identity(registry).ok()?;
        Some((opened, identity))
    }

    /// Whether calls are cached for workspaces of `registry`, and if not, why.
    pub fn status(&self, registry: &Registry) -> CacheStatus {
        if !self.is_enabled() {
            return CacheStatus::Off {
                reason: "turned off by use_cache(False)".to_string(),
            };
        }
        let opened = self.opened();
        let store = match &opened.store {
            Ok(store) => store,
            Err(Refusal::Off(reason)) => {
                return CacheStatus::Off {
                    reason: reason.clone(),
                };
            }
            Err(Refusal::Unusable(reason)) => {
                return CacheStatus::Unavailable {
                    reason: reason.clone(),
                };
            }
        };
        match opened.identity(registry) {
            Ok(_) => CacheStatus::Active {
                directory: store.root().to_path_buf(),
                size_limit: store.size_limit(),
                statistics: self.statistics(),
            },
            Err(reason) => CacheStatus::Unavailable { reason },
        }
    }

    pub fn statistics(&self) -> CacheStatistics {
        CacheStatistics {
            hits: self.hits.load(Ordering::Relaxed),
            misses: self.misses.load(Ordering::Relaxed),
            writes: self.writes.load(Ordering::Relaxed),
        }
    }

    /// Evicts down to the cap now; `None` if the cache is not open.
    pub fn sweep(&self) -> Option<SweepReport> {
        let opened = self.opened();
        let store = opened.store.as_ref().ok()?;
        Some(store.sweep(&|| false))
    }

    pub(crate) fn count_hit(&self) {
        self.hits.fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn count_miss(&self) {
        self.misses.fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn count_write(&self) {
        self.writes.fetch_add(1, Ordering::Relaxed);
    }

    /// The stored entries for these keys, as bytes (for save files);
    /// missing or damaged ones are left out.
    pub(crate) fn export(&self, registry: &Registry, keys: &[u128]) -> Vec<Vec<u8>> {
        let Some((opened, _)) = self.active(registry) else {
            return Vec::new();
        };
        let Ok(store) = &opened.store else {
            return Vec::new();
        };
        keys.iter()
            .filter_map(|&key| {
                let bytes = store.read(key)?;
                let entry = verify(&bytes)?;
                (entry.key == key).then_some(())?;
                Some(bytes)
            })
            .collect()
    }

    /// Stores entries from a save file that this build wrote; returns how
    /// many were stored. Entries from other builds are ignored.
    pub(crate) fn import(&self, ctx: &Ctx<'_>, entries: &[&[u8]]) -> usize {
        let Some((opened, identity)) = self.active(ctx.registry()) else {
            return 0;
        };
        let Ok(store) = &opened.store else {
            return 0;
        };
        entries
            .iter()
            .filter(|bytes| {
                verify(bytes).is_some_and(|entry| {
                    entry.identity == identity
                        && store
                            .write(entry.key, bytes, &|| ctx.check().is_err())
                            .is_ok()
                })
            })
            .count()
    }
}

pub(crate) fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}
