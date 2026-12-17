use std::sync::Arc;
use std::time::Duration;

use cedar_execution::{CancelToken, Clock, EngineMemory, FakeClock, Limits, Run};

/// A run on a fake clock with the given limits and thread count.
pub fn fake_run(limits: Limits, threads: usize) -> (Run, Arc<FakeClock>, CancelToken) {
    let clock = FakeClock::new();
    let cancel = CancelToken::new();
    let run = Run::new(
        limits,
        Clock::Fake(clock.clone()),
        cancel.clone(),
        EngineMemory::new(),
        threads,
    );
    (run, clock, cancel)
}

pub fn seconds(count: u64) -> Duration {
    Duration::from_secs(count)
}
