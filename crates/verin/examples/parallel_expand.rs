//! Measures `expand` of Fateman's product `f · (f + 1)`, `f = (1 + x + y +
//! z)^N`, on 1, 2, and 4 threads: the polynomial product splits the left
//! factor's rows into chunks that run in parallel (see
//! docs/design/parallelism.md).
//!
//! ```text
//! cargo run --release -p verin --example parallel_expand -- [N] [repeats]
//! ```
//!
//! Instructions and cycles are the whole process's, so they sum over
//! threads (CPU work); wall time shows the speedup and is meaningful only
//! on a quiet machine (1-minute load under 4, no gate running).

use std::sync::Arc;
use std::time::{Duration, Instant};

use verin::*;
use verin_test_counters::process_counters;

/// Wall time, instructions, cycles, and the result's text length and hash
/// for one fresh workspace.
fn expand_once(power: u32, threads: usize) -> (Duration, u64, u64, usize, u64) {
    let workspace = Workspace::new(registry());
    let run = Run::new(
        Limits::default(),
        Clock::system(),
        CancelToken::new(),
        workspace.engine_memory().clone(),
        threads,
    );
    let settings = Arc::new(Settings {
        threads,
        ..Settings::default()
    });
    workspace.run(settings, &run, |ctx| {
        let text = format!("(1 + x + y + z)**{power} * ((1 + x + y + z)**{power} + 1)");
        let e = ctx.parse(&text, ParseOptions::default()).unwrap();
        let before = process_counters();
        let start = Instant::now();
        let expanded = ctx
            .force(ctx.expand(e, ExpandOptions::default()).unwrap())
            .unwrap();
        let wall = start.elapsed();
        let after = process_counters();
        let shown = ctx.to_text(expanded, ToTextOptions::default()).unwrap();
        let hash = shown.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| {
            (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3)
        });
        (
            wall,
            after.instructions.unwrap_or(0) - before.instructions.unwrap_or(0),
            after.cycles.unwrap_or(0) - before.cycles.unwrap_or(0),
            shown.len(),
            hash,
        )
    })
}

fn main() {
    let arguments: Vec<u32> = std::env::args()
        .skip(1)
        .map(|argument| argument.parse().expect("numbers: N repeats"))
        .collect();
    let power = arguments.first().copied().unwrap_or(20);
    let repeats = arguments.get(1).copied().unwrap_or(3);
    println!("expand (1 + x + y + z)^{power} · ((1 + x + y + z)^{power} + 1), best of {repeats}");
    println!(
        "{:<10} {:>10} {:>16} {:>16} {:>8}",
        "threads", "wall ms", "instructions", "cycles", "speedup"
    );
    let mut one_thread = None;
    let mut expected = None;
    for threads in [1, 2, 4] {
        let mut best: Option<(Duration, u64, u64, usize, u64)> = None;
        for _ in 0..repeats {
            let sample = expand_once(power, threads);
            if best.as_ref().is_none_or(|b| sample.0 < b.0) {
                best = Some(sample);
            }
        }
        let (wall, instructions, cycles, length, hash) = best.expect("a repeat");
        assert_eq!(
            *expected.get_or_insert((length, hash)),
            (length, hash),
            "{threads} threads"
        );
        let base = *one_thread.get_or_insert(wall);
        println!(
            "{:<10} {:>10.1} {:>16} {:>16} {:>7.2}x",
            threads,
            wall.as_secs_f64() * 1e3,
            instructions,
            cycles,
            base.as_secs_f64() / wall.as_secs_f64()
        );
    }
}
