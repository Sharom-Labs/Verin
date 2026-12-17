use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

/// Where a [`Run`](crate::Run) reads the time.
///
/// Tests use [`FakeClock`], so a test of "time limit reached after 5 s" runs
/// in microseconds and nothing in a test ever sleeps.
#[derive(Clone, Debug)]
pub enum Clock {
    /// The real monotonic clock.
    System { start: Instant },
    /// A clock that only moves when told to.
    Fake(Arc<FakeClock>),
}

impl Clock {
    /// The real clock, starting now.
    pub fn system() -> Clock {
        Clock::System {
            start: Instant::now(),
        }
    }

    /// Time elapsed since this clock started.
    pub fn elapsed(&self) -> Duration {
        match self {
            Clock::System { start } => start.elapsed(),
            Clock::Fake(fake) => fake.elapsed(),
        }
    }
}

/// A manually advanced clock for tests.
#[derive(Debug, Default)]
pub struct FakeClock {
    nanoseconds: AtomicU64,
}

impl FakeClock {
    pub fn new() -> Arc<FakeClock> {
        Arc::new(FakeClock::default())
    }

    /// Moves the clock forward.
    pub fn advance(&self, by: Duration) {
        let nanos = u64::try_from(by.as_nanos()).unwrap_or(u64::MAX);
        // Saturates (about 584 years) instead of wrapping back to zero.
        let mut now = self.nanoseconds.load(Ordering::SeqCst);
        loop {
            let next = now.saturating_add(nanos);
            match self.nanoseconds.compare_exchange_weak(
                now,
                next,
                Ordering::SeqCst,
                Ordering::SeqCst,
            ) {
                Ok(_) => break,
                Err(actual) => now = actual,
            }
        }
    }

    pub fn elapsed(&self) -> Duration {
        Duration::from_nanos(self.nanoseconds.load(Ordering::SeqCst))
    }
}
