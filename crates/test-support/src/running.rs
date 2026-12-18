use std::cell::RefCell;
use std::sync::Once;
use std::time::Instant;

use verin_execution::EngineMemory;
use verin_test_counters::{
    ThreadAllocations, load_executable_pages, process_counters, process_live_bytes,
    thread_allocations,
};

use crate::Measurement;

/// Starts measuring the current test. Call it first in the test body.
///
/// The first call in a process first loads every page of the executable, so
/// the one-time page-in cost lands on no test (see
/// [`verin_test_counters::load_executable_pages`]).
pub fn start() -> RunningTest {
    static LOADED: Once = Once::new();
    LOADED.call_once(|| {
        load_executable_pages();
    });
    ThreadAllocations::reset_peak();
    let allocations = thread_allocations();
    let instructions = process_counters().instructions;
    RunningTest {
        tracked: RefCell::new(Vec::new()),
        allocations,
        instructions,
        started: Instant::now(),
        finished: false,
    }
}

/// A test being measured. Ends when dropped or [`RunningTest::finish`]ed.
#[derive(Debug)]
pub struct RunningTest {
    tracked: RefCell<Vec<Tracked>>,
    allocations: ThreadAllocations,
    instructions: Option<u64>,
    started: Instant,
    finished: bool,
}

#[derive(Debug)]
struct Tracked {
    memory: EngineMemory,
    bytes_at_start: u64,
}

impl RunningTest {
    /// Checks at the end of the test that `memory` is back to the bytes it
    /// holds now, and records its peak.
    pub fn track_engine_memory(&self, memory: &EngineMemory) {
        self.tracked.borrow_mut().push(Tracked {
            memory: memory.clone(),
            bytes_at_start: memory.current(),
        });
    }

    /// Ends the test now: records it, panics if tracked engine memory
    /// leaked, and returns what was measured.
    pub fn finish(mut self) -> Measurement {
        self.end().unwrap_or_default()
    }

    fn end(&mut self) -> Option<Measurement> {
        if self.finished {
            return None;
        }
        self.finished = true;
        // Read the clocks first so bookkeeping below is not measured.
        let wall = self.started.elapsed();
        let instructions_now = process_counters().instructions;
        let allocations_now = thread_allocations();

        let tracked = self.tracked.borrow();
        let engine_peak_bytes = (!tracked.is_empty()).then(|| {
            tracked
                .iter()
                .map(|t| t.memory.peak().saturating_sub(t.bytes_at_start))
                .sum()
        });
        let engine_leaked_bytes = (!tracked.is_empty()).then(|| {
            tracked
                .iter()
                .map(|t| t.memory.current().saturating_sub(t.bytes_at_start))
                .sum::<u64>()
        });
        let panicked = std::thread::panicking();
        let measurement = Measurement {
            test: std::thread::current()
                .name()
                .unwrap_or("unnamed")
                .to_string(),
            wall_nanoseconds: u64::try_from(wall.as_nanos()).unwrap_or(u64::MAX),
            instructions: match (self.instructions, instructions_now) {
                (Some(before), Some(after)) => Some(after.saturating_sub(before)),
                _ => None,
            },
            allocations: allocations_now.allocations - self.allocations.allocations,
            allocated_bytes: allocations_now.allocated_bytes - self.allocations.allocated_bytes,
            peak_heap_bytes: (allocations_now.peak_live_bytes - self.allocations.live_bytes).max(0)
                as u64,
            retained_heap_bytes: allocations_now.live_bytes - self.allocations.live_bytes,
            engine_peak_bytes,
            engine_leaked_bytes,
            process_live_bytes: process_live_bytes(),
            panicked,
        };
        measurement.append_to_runner_file();
        if let Some(leaked) = engine_leaked_bytes.filter(|&bytes| bytes > 0)
            && !panicked
        {
            panic!(
                "test leaked {leaked} engine-accounted bytes (its workspace must return every byte)"
            );
        }
        Some(measurement)
    }
}

impl Drop for RunningTest {
    fn drop(&mut self) {
        self.end();
    }
}
