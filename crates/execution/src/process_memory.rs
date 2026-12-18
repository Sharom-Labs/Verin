use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

/// The process's current resident memory in bytes, where available.
/// Linux reads `VmRSS`; macOS asks the kernel for its own task information.
/// Other platforms, or a failed sample, return `None`.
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

#[cfg(target_os = "macos")]
#[allow(unsafe_code, reason = "proc_pidinfo is the Darwin API for current RSS")]
fn resident_memory_for_platform() -> Option<u64> {
    use std::mem::{MaybeUninit, size_of};

    let mut info = MaybeUninit::<libc::proc_taskinfo>::uninit();
    let size = i32::try_from(size_of::<libc::proc_taskinfo>()).ok()?;
    let pid = i32::try_from(std::process::id()).ok()?;
    // SAFETY: The flavor uses exactly a proc_taskinfo buffer; its pointer is
    // aligned, writable for `size` bytes, and valid for this synchronous call.
    let written = unsafe {
        libc::proc_pidinfo(
            pid,
            libc::PROC_PIDTASKINFO,
            0,
            info.as_mut_ptr().cast(),
            size,
        )
    };
    if written != size {
        return None;
    }
    // SAFETY: A complete successful PROC_PIDTASKINFO reply initialized all
    // fields of this C struct. Short replies are rejected above.
    let info = unsafe { info.assume_init() };
    Some(info.pti_resident_size)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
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
