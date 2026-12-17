use std::hint::black_box;

use cedar_test_support::{EngineMemory, start};

#[test]
fn allocations_on_the_test_thread_are_counted() {
    let test = start();
    let buffer: Vec<u8> = black_box(Vec::with_capacity(10_000));
    drop(buffer);
    let measurement = test.finish();
    assert!(measurement.allocations >= 1);
    assert!(measurement.allocated_bytes >= 10_000);
    assert!(measurement.peak_heap_bytes >= 10_000);
    assert_eq!(measurement.retained_heap_bytes, 0);
}

#[test]
fn allocation_counts_are_deterministic() {
    let count = || {
        let test = start();
        let strings: Vec<String> = (0..100).map(|i| black_box(i.to_string())).collect();
        drop(strings);
        test.finish().allocations
    };
    assert_eq!(count(), count());
}

#[test]
fn the_test_name_is_the_libtest_name() {
    let measurement = start().finish();
    assert!(
        measurement
            .test
            .ends_with("running::the_test_name_is_the_libtest_name"),
        "{}",
        measurement.test
    );
}

#[test]
fn engine_memory_peak_is_recorded() {
    let test = start();
    let memory = EngineMemory::new();
    test.track_engine_memory(&memory);
    memory.allocate(4_096);
    memory.release(4_096);
    let measurement = test.finish();
    assert_eq!(measurement.engine_peak_bytes, Some(4_096));
    assert_eq!(measurement.engine_leaked_bytes, Some(0));
}

#[test]
#[should_panic(expected = "test leaked 24 engine-accounted bytes")]
fn a_test_that_keeps_engine_bytes_fails() {
    let test = start();
    let memory = EngineMemory::new();
    test.track_engine_memory(&memory);
    memory.allocate(24);
}

#[test]
fn bytes_held_before_tracking_are_not_leaks() {
    let memory = EngineMemory::new();
    memory.allocate(100);
    let test = start();
    test.track_engine_memory(&memory);
    memory.allocate(8);
    memory.release(8);
    assert_eq!(test.finish().engine_leaked_bytes, Some(0));
}

#[test]
fn loaded_executable_pages_stay_loaded() {
    let _test = start();
    // `start` already loaded them once in this process; loading again must
    // fault nothing in: about 150 instructions per 4 KiB in a debug build
    // (with the counter reads), not the ~25,000 per
    // 4 KiB that a first, signature-checked touch pays. The count is per
    // process, so under plain `cargo test` other test threads add to it:
    // the cheapest of several loads is the one to judge.
    let pages = cedar_test_counters::load_executable_pages();
    if cfg!(target_os = "macos") {
        assert!(pages > 0);
    }
    let cheapest = (0..20)
        .filter_map(|_| {
            let before = cedar_test_counters::process_counters().instructions?;
            assert_eq!(cedar_test_counters::load_executable_pages(), pages);
            let after = cedar_test_counters::process_counters().instructions?;
            Some(after - before)
        })
        .min();
    if let Some(cheapest) = cheapest {
        let per_page = cheapest / pages.max(1) as u64;
        assert!(per_page < 1_000, "{per_page} instructions per loaded page");
    }
}
