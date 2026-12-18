//! Calls through the cache: hits, misses, what is never stored, and
//! recording.

use std::sync::Arc;
use std::time::Duration;

use verin_checking::{RecordedStep, record};
use verin_execution::FakeClock;
use verin_kernel::*;
use verin_storage::CacheConfig;

use crate::support::*;

#[test]
#[ignore = "slow: temporary directory"]
fn a_result_is_computed_once_across_workspaces() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    for expected in [1, 0, 0] {
        let workspace = workspace_with(registry(), &cache);
        run(&workspace, &clock, |ctx| {
            let x = member(ctx, "x", "Reals")?;
            let (value, computed) = call(ctx, "test.double", x)?;
            assert_eq!(value, Value::Expr(ctx.add(x, x)?));
            assert_eq!(computed, expected);
            Ok(())
        });
    }
    assert_eq!(entry_files(directory.path()).len(), 1);
}

#[test]
#[ignore = "slow: temporary directory"]
fn different_arguments_or_result_settings_are_different_entries() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    let workspace = workspace_with(registry(), &cache);
    run(&workspace, &clock, |ctx| {
        let x = symbol(ctx, "x");
        let real_x = {
            // Another workspace: same name, another domain.
            let other = workspace_with(registry(), &cache);
            run(&other, &clock, |ctx| {
                let x = member(ctx, "x", "Reals")?;
                call(ctx, "test.double", x)
            });
            x
        };
        assert_eq!(call(ctx, "test.double", real_x)?.1, 1);
        let precise = Arc::new(Settings {
            precision_bits: 300,
            ..Settings::default()
        });
        let computed = ctx
            .with_settings(precise, |ctx| call(ctx, "test.double", x))?
            .1;
        assert_eq!(computed, 1);
        // Limits and threads never change a result: same entry.
        let limited = Arc::new(Settings {
            threads: 3,
            time_limit: Some(Duration::from_secs(60)),
            ..Settings::default()
        });
        let computed = ctx
            .with_settings(limited, |ctx| call(ctx, "test.double", x))?
            .1;
        assert_eq!(computed, 0);
        Ok(())
    });
    assert_eq!(entry_files(directory.path()).len(), 3);
}

#[test]
#[ignore = "slow: temporary directory"]
fn quick_results_failures_and_fresh_symbols_are_not_stored() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = verin_storage::DiskCache::new(CacheConfig {
        minimum_work: Duration::from_secs(1),
        ..config(directory.path(), &clock)
    });
    let workspace = workspace_with(registry(), &cache);
    run(&workspace, &clock, |ctx| {
        let x = symbol(ctx, "x");
        for _ in 0..2 {
            assert_eq!(call(ctx, "test.quick", x)?.1, 1);
            assert_eq!(call(ctx, "test.fresh", x)?.1, 1);
            let before = computed();
            let error = ctx
                .call_named("test.failing", &[Value::Expr(x)])
                .unwrap_err();
            assert_eq!(error.kind, ErrorKind::IntegralNotFound);
            assert_eq!(computed() - before, 1);
        }
        // Two seconds of work: stored.
        assert_eq!(call(ctx, "test.double", x)?.1, 1);
        assert_eq!(call(ctx, "test.double", x)?.1, 0);
        Ok(())
    });
    assert_eq!(entry_files(directory.path()).len(), 1);
}

#[test]
#[ignore = "slow: temporary directory"]
fn calls_inside_assume_scopes_are_not_cached() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    let workspace = workspace_with(registry(), &cache);
    run(&workspace, &clock, |ctx| {
        let x = symbol(ctx, "x");
        ctx.with_assumed_facts(&[(x, Facts::default())], |ctx| call(ctx, "test.double", x))?;
        Ok(())
    });
    assert!(entry_files(directory.path()).is_empty());
}

fn steps_of(ctx: &Ctx<'_>, x: Expr) -> (Value, Vec<RecordedStep>, usize) {
    let (result, recording) = record(ctx, |ctx| call(ctx, "test.double", x));
    let (value, computed) = result.unwrap();
    (value, recording.take(), computed)
}

#[test]
#[ignore = "slow: temporary directory"]
fn hits_replay_the_recorded_steps() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    let first = workspace_with(registry(), &cache);
    let steps = run(&first, &clock, |ctx| {
        let x = symbol(ctx, "x");
        let (value, steps, computed) = steps_of(ctx, x);
        assert_eq!(value, Value::Expr(ctx.add(x, x)?));
        assert_eq!(computed, 1);
        // Its inner step, the construction citing theorems, and its own.
        assert_eq!(steps.len(), 3, "{steps:?}");
        Ok(steps.len())
    });
    let second = workspace_with(registry(), &cache);
    run(&second, &clock, |ctx| {
        let x = symbol(ctx, "x");
        let (replayed, replayed_steps, computed) = steps_of(ctx, x);
        assert_eq!(computed, 0);
        assert_eq!(replayed_steps.len(), steps);
        let RecordedStep::Operation(last) = replayed_steps.last().unwrap() else {
            panic!("the call's own step comes last");
        };
        assert_eq!(ctx.registry().operation_name(last.operation), "test.double");
        assert_eq!(last.output, replayed);
        assert_eq!(replayed, Value::Expr(ctx.add(x, x)?));
        Ok(())
    });
}

#[test]
#[ignore = "slow: temporary directory"]
fn inside_a_recording_an_entry_without_steps_is_recomputed() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    let workspace = workspace_with(registry(), &cache);
    run(&workspace, &clock, |ctx| {
        let x = symbol(ctx, "x");
        assert_eq!(call(ctx, "test.double", x)?.1, 1);
        let (_, steps, computed) = steps_of(ctx, x);
        assert_eq!((steps.len(), computed), (3, 1));
        // Now stored with steps: replayed, not recomputed.
        let (_, steps, computed) = steps_of(ctx, x);
        assert_eq!((steps.len(), computed), (3, 0));
        // Outside a recording, the same entry answers too.
        assert_eq!(call(ctx, "test.double", x)?.1, 0);
        Ok(())
    });
}
