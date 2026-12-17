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
