//! Where the cache reads the date: entry use times for least-recently-used
//! eviction, the age of abandoned temporary files, and save dates.

use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use verin_execution::FakeClock;

/// The system date, or a fake one for tests: the Unix epoch plus the fake
/// clock's elapsed time, so tests control every date and never sleep.
#[derive(Clone, Debug)]
pub enum WallClock {
    System,
    Fake(Arc<FakeClock>),
}

impl WallClock {
    pub fn now(&self) -> SystemTime {
        match self {
            WallClock::System => SystemTime::now(),
            WallClock::Fake(fake) => UNIX_EPOCH + fake.elapsed(),
        }
    }

    /// Whole seconds since the Unix epoch (0 before it).
    pub fn seconds(&self) -> u64 {
        self.now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or(Duration::ZERO)
            .as_secs()
    }
}
