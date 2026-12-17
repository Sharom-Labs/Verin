use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicI64, Ordering};

/// A global allocator that forwards to [`System`] and counts what it does.
///
/// Per thread it counts allocation calls, bytes requested, and live bytes
/// with their peak; per process it tracks live bytes. Reallocation counts as
/// one allocation of the growth (shrinking releases bytes).
///
/// Install it with `#[global_allocator]` (that attribute is safe; only this
/// implementation needs `unsafe`).
#[derive(Clone, Copy, Debug, Default)]
pub struct CountingAllocator;

/// A snapshot of the current thread's allocation counters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ThreadAllocations {
    /// Allocation calls (including growing reallocations) on this thread.
    pub allocations: u64,
    /// Bytes requested by those calls.
    pub allocated_bytes: u64,
    /// Bytes allocated minus bytes freed on this thread. Can go negative
    /// when this thread frees memory another thread allocated.
    pub live_bytes: i64,
    /// The highest `live_bytes` since the last [`ThreadAllocations::reset_peak`].
    pub peak_live_bytes: i64,
}

impl ThreadAllocations {
    /// Restarts this thread's peak from its current live bytes.
    pub fn reset_peak() {
        let _ = PEAK.try_with(|peak| {
            let _ = LIVE.try_with(|live| peak.set(live.get()));
        });
    }
}

thread_local! {
    // Const-initialized `Cell`s without destructors: on every platform Rust
    // supports with native thread-locals, accessing these never allocates,
    // so the allocator cannot recurse into itself.
    static ALLOCATIONS: Cell<u64> = const { Cell::new(0) };
    static ALLOCATED_BYTES: Cell<u64> = const { Cell::new(0) };
    static LIVE: Cell<i64> = const { Cell::new(0) };
    static PEAK: Cell<i64> = const { Cell::new(0) };
}

static PROCESS_LIVE: AtomicI64 = AtomicI64::new(0);

/// The current thread's counters.
pub fn thread_allocations() -> ThreadAllocations {
    ThreadAllocations {
        allocations: ALLOCATIONS.try_with(Cell::get).unwrap_or(0),
        allocated_bytes: ALLOCATED_BYTES.try_with(Cell::get).unwrap_or(0),
        live_bytes: LIVE.try_with(Cell::get).unwrap_or(0),
        peak_live_bytes: PEAK.try_with(Cell::get).unwrap_or(0),
    }
}

/// Bytes currently allocated through the counting allocator by the whole
/// process (zero if it is not installed).
pub fn process_live_bytes() -> i64 {
    PROCESS_LIVE.load(Ordering::Relaxed)
}

fn record_allocation(bytes: usize) {
    let bytes_i64 = bytes as i64;
    // `try_with` fails only while a thread's locals are being torn down;
    // counting is then skipped, never a crash.
    let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
    let _ = ALLOCATED_BYTES.try_with(|total| total.set(total.get() + bytes as u64));
    let _ = LIVE.try_with(|live| {
        let now = live.get() + bytes_i64;
        live.set(now);
        let _ = PEAK.try_with(|peak| peak.set(peak.get().max(now)));
    });
    PROCESS_LIVE.fetch_add(bytes_i64, Ordering::Relaxed);
}

fn record_release(bytes: usize) {
    let _ = LIVE.try_with(|live| live.set(live.get() - bytes as i64));
    PROCESS_LIVE.fetch_sub(bytes as i64, Ordering::Relaxed);
}

// SAFETY: every method forwards to `System` with the caller's arguments
// unchanged, so `System`'s guarantees carry over; the bookkeeping only touches
// atomics and allocation-free thread-locals, and never runs on a failed
// (null) allocation.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded unchanged; the caller upholds `alloc`'s contract.
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            record_allocation(layout.size());
        }
        pointer
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded unchanged; the caller upholds `alloc_zeroed`'s contract.
        let pointer = unsafe { System.alloc_zeroed(layout) };
        if !pointer.is_null() {
            record_allocation(layout.size());
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: forwarded unchanged; the caller guarantees `pointer` came
        // from this allocator (hence from `System`) with this `layout`.
        unsafe { System.dealloc(pointer, layout) };
        record_release(layout.size());
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: forwarded unchanged; the caller upholds `realloc`'s contract.
        let new_pointer = unsafe { System.realloc(pointer, layout, new_size) };
        if !new_pointer.is_null() {
            let old_size = layout.size();
            if new_size >= old_size {
                record_allocation(new_size - old_size);
            } else {
                record_release(old_size - new_size);
            }
        }
        new_pointer
    }
}
