//! Dev-only support that every Cedar test binary links.
//!
//! Linking this crate installs the counting allocator for the whole test
//! binary. A test marks its measured region with [`start`]; when the
//! returned [`RunningTest`] ends (dropped or [`RunningTest::finish`]ed) it
//!
//! - checks that every tracked [`EngineMemory`] returned every byte it
//!   accounted for during the test, failing the test that leaked;
//! - when run under `cedar-test-runner`, records wall time, the hardware
//!   instruction count, allocation count and bytes, peak heap bytes, and peak
//!   engine-accounted bytes for the runner to compare against baselines.
//!
//! ```ignore
//! #[test]
//! fn adding_zero_changes_nothing() {
//!     let test = cedar_test_support::start();
//!     let workspace = Workspace::new(registry());
//!     test.track_engine_memory(workspace.engine_memory());
//!     // ...
//! } // the workspace drops first, then `test` checks and records
//! ```
//!
//! Declare the `RunningTest` first so it drops last, after the workspace.

mod record;
mod running;

pub use cedar_execution::EngineMemory;
pub use cedar_test_counters::{CountingAllocator, ThreadAllocations, thread_allocations};
pub use record::{MEASUREMENTS_VARIABLE, Measurement};
pub use running::{RunningTest, start};

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;
