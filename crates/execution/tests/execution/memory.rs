use cedar_execution::EngineMemory;

#[test]
fn tracks_current_and_peak_bytes() {
    let memory = EngineMemory::new();
    memory.allocate(100);
    memory.allocate(50);
    memory.release(120);
    assert_eq!(memory.current(), 30);
    assert_eq!(memory.peak(), 150);
}

#[test]
fn clones_share_one_counter() {
    let memory = EngineMemory::new();
    let clone = memory.clone();
    clone.allocate(7);
    assert_eq!(memory.current(), 7);
    memory.release(7);
    assert_eq!(clone.current(), 0);
}
