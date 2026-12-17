//! Dev-only counters that need `unsafe`: the single audited exception to the
//! workspace's `unsafe_code = "forbid"`.
//!
//! - [`CountingAllocator`]: a `GlobalAlloc` wrapper around the system
//!   allocator that counts allocations and bytes per thread (deterministic,
//!   so immune to machine contention) and live bytes per process.
//! - [`process_counters`]: hardware instruction count and physical footprint
//!   of this process, where the operating system exposes them without
//!   special privileges (macOS on Apple Silicon today).
//! - [`load_executable_pages`]: touches every page of the executable once,
//!   so lazy page-ins (and macOS code-signature checks) are not counted in a
//!   measured region.
//!
//! Nothing here is linked by the engine. `cedar-test-support` builds the safe
//! measurement API on top and installs the allocator in test binaries.

mod allocator;
mod executable;
mod hardware;

pub use allocator::{CountingAllocator, ThreadAllocations, process_live_bytes, thread_allocations};
pub use executable::load_executable_pages;
pub use hardware::{ProcessCounters, process_counters};
