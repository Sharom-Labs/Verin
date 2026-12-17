use std::time::Duration;

/// Guard rails for one call. All optional; `None` means unlimited.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Limits {
    pub time_limit: Option<Duration>,
    /// Whole-process resident memory, in bytes, sampled at checkpoints.
    pub memory_limit: Option<u64>,
    /// Memory the engine allocates and tracks itself, in bytes.
    pub memory_limit_engine: Option<u64>,
}
