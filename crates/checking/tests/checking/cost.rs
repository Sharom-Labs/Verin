//! Recording cost, in retired instructions (release build, macOS):
//! `cargo test --release -p verin-checking --test checking recording_cost -- --ignored --nocapture`

use std::sync::Arc;

use verin_checking::{Recording, record};
use verin_kernel::*;

use crate::support::*;
use crate::workload::construction_workload;

const ROUNDS: i64 = 200;
const REPEATS: usize = 7;

/// Median instructions of `body` over `REPEATS` runs, each in a fresh
/// workspace.
fn instructions(mut body: impl FnMut(&Ctx<'_>)) -> u64 {
    let mut counts = Vec::new();
    for _ in 0..REPEATS {
        let workspace = Workspace::new(registry());
        let run = verin_execution::Run::unlimited();
        workspace.run(Arc::new(Settings::default()), &run, |ctx| {
            let before = verin_test_counters::process_counters()
                .instructions
                .unwrap_or(0);
            body(ctx);
            let after = verin_test_counters::process_counters()
                .instructions
                .unwrap_or(0);
            counts.push(after - before);
        });
    }
    counts.sort_unstable();
    counts[REPEATS / 2]
}

#[test]
#[ignore = "slow: measures recording cost"]
fn recording_cost() {
    // Warm up the allocator and caches: the first run costs about 1.5% more.
    instructions(|ctx| {
        construction_workload(ctx, ROUNDS).unwrap();
    });
    let off = instructions(|ctx| {
        construction_workload(ctx, ROUNDS).unwrap();
    });
    let attached = instructions(|ctx| {
        ctx.with_recorder(Arc::new(Recording::new()), |ctx| {
            construction_workload(ctx, ROUNDS).unwrap();
        });
    });
    // Recording on in the settings but no recorder: nothing is recorded, so
    // construction must cost what it costs with recording off.
    let unrecorded = instructions(|ctx| {
        let settings = Arc::new(Settings {
            recording: true,
            ..Settings::clone(ctx.settings())
        });
        ctx.with_settings(settings, |ctx| {
            construction_workload(ctx, ROUNDS).unwrap();
        });
    });
    let mut steps = 0;
    let on = instructions(|ctx| {
        let (result, recording) = record(ctx, |ctx| construction_workload(ctx, ROUNDS));
        result.unwrap();
        steps = recording.len();
    });
    let off_again = instructions(|ctx| {
        construction_workload(ctx, ROUNDS).unwrap();
    });
    let percent = |count: u64| 100.0 * (count as f64 - off_again as f64) / off_again as f64;
    println!("recording off:                 {off_again:>12} instructions");
    println!(
        "recording off (A/A):           {off:>12} ({:+.2}%)",
        percent(off)
    );
    println!(
        "settings on, no recorder:      {unrecorded:>12} ({:+.2}%)",
        percent(unrecorded)
    );
    println!(
        "recorder attached, off:        {attached:>12} ({:+.2}%)",
        percent(attached)
    );
    println!(
        "recording on ({steps} steps): {on:>12} ({:+.2}%)",
        percent(on)
    );
}
