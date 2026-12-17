//! Measures the multi-modular determinant on 1, 2, and 4 threads against
//! Bareiss elimination, and the cost of starting workers per call against
//! dispatching to a persistent pool.
//!
//! ```text
//! cargo run --release -p cedar-linear-algebra --example parallel_determinant -- [size] [limbs] [repeats]
//! ```
//!
//! Instructions and cycles are the whole process's, so they sum over threads
//! (CPU work); wall time shows the parallel speedup and is meaningful only on
//! a quiet machine (1-minute load well under the core count). Recorded in
//! docs/measurements/2026-12-17-parallel-determinant.md.

use std::sync::mpsc;
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

use cedar_execution::{CancelToken, Clock, EngineMemory, Limits, Run};
use cedar_kernel::Integer;
use cedar_linear_algebra::exact::{integer, multimodular};
use cedar_test_counters::process_counters;

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// `limbs` 64-bit limbs, either sign; 0 limbs: a digit in `-9..=9`.
    fn integer(&mut self, limbs: usize) -> Integer {
        if limbs == 0 {
            return Integer::from_i64((self.next() % 19) as i64 - 9);
        }
        let mut value = Integer::ZERO;
        for _ in 0..limbs {
            value = value.shift_left(64).add(&Integer::from_u64(self.next()));
        }
        if self.next() % 2 == 0 {
            value.negate()
        } else {
            value
        }
    }
}

fn run_with_threads(threads: usize) -> Run {
    Run::new(
        Limits::default(),
        Clock::system(),
        CancelToken::new(),
        EngineMemory::new(),
        threads,
    )
}

/// Wall time, instructions, and cycles of the cheapest of `repeats` runs
/// (by wall time), with the result.
fn measure<R>(repeats: usize, mut body: impl FnMut() -> R) -> (Duration, u64, u64, R) {
    let mut best: Option<(Duration, u64, u64, R)> = None;
    for _ in 0..repeats {
        let before = process_counters();
        let start = Instant::now();
        let result = body();
        let wall = start.elapsed();
        let after = process_counters();
        let instructions = after.instructions.unwrap_or(0) - before.instructions.unwrap_or(0);
        let cycles = after.cycles.unwrap_or(0) - before.cycles.unwrap_or(0);
        if best.as_ref().is_none_or(|(time, ..)| wall < *time) {
            best = Some((wall, instructions, cycles, result));
        }
    }
    best.expect("at least one repeat")
}

fn determinants(size: usize, limbs: usize, repeats: usize) {
    let mut random = Random(0x5eed_d371);
    let entries: Vec<Integer> = (0..size * size).map(|_| random.integer(limbs)).collect();
    let run = run_with_threads(1);
    let primes = multimodular::primes_needed(size, &entries, &run).unwrap();
    println!("size {size}, {limbs}-limb entries (0: digits), {primes} primes, best of {repeats}");
    println!(
        "{:<22} {:>10} {:>16} {:>16} {:>8}",
        "", "wall ms", "instructions", "cycles", "speedup"
    );
    let (bareiss_wall, instructions, cycles, expected) = measure(repeats, || {
        integer::determinant(size, entries.clone(), &run).unwrap()
    });
    println!(
        "{:<22} {:>10.1} {:>16} {:>16} {:>8}",
        "Bareiss",
        bareiss_wall.as_secs_f64() * 1e3,
        instructions,
        cycles,
        "-"
    );
    let mut one_thread = None;
    for threads in [1, 2, 4] {
        let run = run_with_threads(threads);
        let (wall, instructions, cycles, found) = measure(repeats, || {
            multimodular::determinant_with_threshold(size, &entries, &run, 0).unwrap()
        });
        assert_eq!(found, expected, "{threads} threads");
        let base = *one_thread.get_or_insert(wall);
        println!(
            "{:<22} {:>10.1} {:>16} {:>16} {:>7.2}x",
            format!("multi-modular, {threads} thr"),
            wall.as_secs_f64() * 1e3,
            instructions,
            cycles,
            base.as_secs_f64() / wall.as_secs_f64()
        );
    }
}

/// Per call: starting `workers` scoped threads that do nothing, against
/// sending `workers` empty jobs to a persistent pool and waiting for them.
fn dispatch(workers: usize, calls: usize) {
    let start = Instant::now();
    for _ in 0..calls {
        thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| std::hint::black_box(0));
            }
        });
    }
    let spawn = start.elapsed() / calls as u32;

    type Job = Box<dyn FnOnce() + Send>;
    let mut senders: Vec<mpsc::Sender<Job>> = Vec::new();
    let mut handles = Vec::new();
    for _ in 0..workers {
        let (sender, receiver) = mpsc::channel::<Job>();
        senders.push(sender);
        handles.push(thread::spawn(move || {
            while let Ok(job) = receiver.recv() {
                job();
            }
        }));
    }
    let start = Instant::now();
    for _ in 0..calls {
        let done = Arc::new(Barrier::new(workers + 1));
        for sender in &senders {
            let done = done.clone();
            sender
                .send(Box::new(move || {
                    std::hint::black_box(0);
                    done.wait();
                }))
                .unwrap();
        }
        done.wait();
    }
    let pool = start.elapsed() / calls as u32;
    drop(senders);
    for handle in handles {
        handle.join().unwrap();
    }
    println!(
        "{workers} workers: spawn per call {:>7.1} us, pool dispatch per call {:>7.1} us",
        spawn.as_secs_f64() * 1e6,
        pool.as_secs_f64() * 1e6
    );
}

fn main() {
    let arguments: Vec<usize> = std::env::args()
        .skip(1)
        .map(|argument| argument.parse().expect("numbers: size limbs repeats"))
        .collect();
    let size = arguments.first().copied().unwrap_or(80);
    let limbs = arguments.get(1).copied().unwrap_or(1);
    let repeats = arguments.get(2).copied().unwrap_or(3);
    let load = std::fs::read_to_string("/proc/loadavg").ok();
    if let Some(load) = load {
        println!("load: {}", load.trim());
    }
    determinants(size, limbs, repeats);
    for workers in [1, 2, 4] {
        dispatch(workers, 2_000);
    }
}
