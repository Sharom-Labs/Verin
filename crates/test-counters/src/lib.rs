//! Dev-only counters that need `unsafe`: the single audited exception to the
//! workspace's `unsafe_code = "forbid"`.
//!
//! - [`CountingAllocator`]: a `GlobalAlloc` wrapper around the system
//!   allocator that counts allocations and bytes per thread (deterministic,
//!   so immune to machine contention) and live bytes per process.
//! - [`process_counters`]: hardware instruction count and physical footprint
//!   of this process, where the operating system exposes them without
//!   special privileges (macOS on Apple Silicon today).
//!
//! Nothing here is linked by the engine. `cedar-test-support` builds the safe
//! measurement API on top and installs the allocator in test binaries.

mod allocator;
mod hardware;

pub use allocator::{CountingAllocator, ThreadAllocations, process_live_bytes, thread_allocations};
pub use hardware::{ProcessCounters, process_counters};
