use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

/// A shared counter of engine-accounted bytes.
///
/// The kernel adds to it when it allocates nodes and tables, and subtracts
/// when a workspace releases them. `memory_limit_engine` is checked against
/// it, and tests use it to detect leaks: a test's workspace must return every
/// byte it accounted for.
#[derive(Clone, Debug, Default)]
pub struct EngineMemory {
    bytes: Arc<AtomicU64>,
    peak: Arc<AtomicU64>,
}

impl EngineMemory {
    pub fn new() -> EngineMemory {
        EngineMemory::default()
    }

    pub fn allocate(&self, bytes: u64) {
        let now = self.bytes.fetch_add(bytes, Ordering::Relaxed) + bytes;
        self.peak.fetch_max(now, Ordering::Relaxed);
    }

    pub fn release(&self, bytes: u64) {
        self.bytes.fetch_sub(bytes, Ordering::Relaxed);
    }

    /// Bytes currently accounted.
    pub fn current(&self) -> u64 {
        self.bytes.load(Ordering::Relaxed)
    }

    /// The most bytes ever accounted at once.
    pub fn peak(&self) -> u64 {
        self.peak.load(Ordering::Relaxed)
    }
}
