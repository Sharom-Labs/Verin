//! What `cache_status()` reports.

use std::fmt;
use std::path::PathBuf;

/// Counts for this process since the cache was opened.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CacheStatistics {
    pub hits: u64,
    pub misses: u64,
    pub writes: u64,
}

/// Whether calls are being cached, and if not, why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CacheStatus {
    Active {
        /// The entries directory.
        directory: PathBuf,
        size_limit: u64,
        statistics: CacheStatistics,
    },
    /// Turned off by the user (`use_cache(False)` or the environment).
    Off { reason: String },
    /// The cache cannot be used here; calls run uncached.
    Unavailable { reason: String },
}

impl CacheStatus {
    pub fn is_active(&self) -> bool {
        matches!(self, CacheStatus::Active { .. })
    }
}

impl fmt::Display for CacheStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CacheStatus::Active {
                directory,
                size_limit,
                statistics,
            } => write!(
                f,
                "caching in {} (limit {size_limit} bytes; {} hits, {} misses, {} writes)",
                directory.display(),
                statistics.hits,
                statistics.misses,
                statistics.writes
            ),
            CacheStatus::Off { reason } => write!(f, "off: {reason}"),
            CacheStatus::Unavailable { reason } => {
                write!(f, "unavailable, running uncached: {reason}")
            }
        }
    }
}
