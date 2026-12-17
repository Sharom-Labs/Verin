//! The fixed calibration workload: a small, deterministic, CPU-bound loop
//! whose time tells how fast this core is running right now.

use std::hint::black_box;
use std::time::Instant;

const ITERATIONS: u32 = 100_000;

/// Runs the workload once and returns a checksum (so it cannot be skipped).
pub fn workload() -> u64 {
    let mut state = black_box(0x9e37_79b9_7f4a_7c15_u64);
    let mut table = [0_u64; 256];
    for _ in 0..ITERATIONS {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        let slot = &mut table[(state & 255) as usize];
        *slot = slot.wrapping_add(state);
    }
    black_box(table.iter().fold(0, |acc, &value| acc ^ value))
}

/// The median wall time of `runs` executions of the workload, in nanoseconds.
pub fn measure(runs: usize) -> u64 {
    let mut times: Vec<u64> = (0..runs.max(1))
        .map(|_| {
            let started = Instant::now();
            black_box(workload());
            u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX)
        })
        .collect();
    times.sort_unstable();
    times[(times.len() - 1) / 2]
}
