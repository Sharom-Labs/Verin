use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

/// The process's resident memory in bytes, if this platform can report it
/// without `unsafe` code or outside crates.
///
/// - Linux: read from `/proc/self/status` (`VmRSS`).
/// - macOS and others: `None`. The resident size is only available through
///   `task_info` (a foreign call, so `unsafe`) or by spawning `ps`, which is
///   far too slow for a checkpoint. Until one of those is approved,
///   `memory_limit` is not enforced there; `memory_limit_engine` still is.
pub fn process_resident_memory() -> Option<u64> {
    resident_memory_for_platform()
}

#[cfg(target_os = "linux")]
fn resident_memory_for_platform() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            let kilobytes: u64 = rest.trim().trim_end_matches("kB").trim().parse().ok()?;
            return kilobytes.checked_mul(1024);
        }
    }
    None
}

#[cfg(not(target_os = "linux"))]
fn resident_memory_for_platform() -> Option<u64> {
    None
}

/// Rate-limits process memory sampling so frequent checkpoints stay cheap.
///
/// Reading the resident size costs microseconds, so a [`Run`](crate::Run)
/// samples at most once per [`SAMPLE_INTERVAL_NANOSECONDS`] of real time and
/// reuses the last measurement in between. The interval is measured on the
/// real clock even under a fake clock: it bounds cost, not semantics.
#[derive(Clone, Debug)]
pub(crate) struct MemorySampler {
    start: Instant,
    /// Nanoseconds after `start` of the last sample; `u64::MAX` before the
    /// first.
    last_sample: Arc<AtomicU64>,
    /// The last measurement; `u64::MAX` when the platform has none.
    last_measured: Arc<AtomicU64>,
}

const SAMPLE_INTERVAL_NANOSECONDS: u64 = 10_000_000;
const UNMEASURED: u64 = u64::MAX;

impl MemorySampler {
    pub(crate) fn new() -> MemorySampler {
        MemorySampler {
            start: Instant::now(),
            last_sample: Arc::new(AtomicU64::new(u64::MAX)),
            last_measured: Arc::new(AtomicU64::new(UNMEASURED)),
        }
    }

    /// The resident memory, sampled afresh when the last sample is stale.
    pub(crate) fn resident_memory(&self) -> Option<u64> {
        let now = u64::try_from(self.start.elapsed().as_nanos()).unwrap_or(u64::MAX - 1);
        let last = self.last_sample.load(Ordering::Relaxed);
        let stale = last == u64::MAX || now.saturating_sub(last) >= SAMPLE_INTERVAL_NANOSECONDS;
        if stale {
            let measured = process_resident_memory().unwrap_or(UNMEASURED);
            self.last_measured.store(measured, Ordering::Relaxed);
            self.last_sample.store(now, Ordering::Relaxed);
        }
        match self.last_measured.load(Ordering::Relaxed) {
            UNMEASURED => None,
            measured => Some(measured),
        }
    }
}
