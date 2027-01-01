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
    // With short hashes calls share files, and replace each other's entries.
    if SHORT_HASHES {
        return;
    }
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
fn short_calls_are_not_stored() {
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
#[ignore = "slow: several disk entries and a transfer between caches"]
fn fresh_unevaluated_and_negative_outcomes_equal_recomputation_after_load() {
    use verin_storage::{SaveOptions, SavedItem, load, save};
    let source = TemporaryDirectory::new();
    let destination = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let source_cache = cache(source.path(), &clock);
    let workspace = workspace_with(registry(), &source_cache);
    // Vary the invocation key: each fresh symbol must retain its distinct
    // identity even when it crosses both the save and cache formats.
    let inputs = [2, -5, 0, 13];
    let saved = run(&workspace, &clock, |ctx| {
        let mut items = Vec::new();
        for n in inputs {
            let x = ctx.integer(Integer::from_i64(n))?;
            let (fresh, ran) = call(ctx, "test.fresh", x)?;
            assert_eq!(ran, 1);
            items.push((n.to_string(), SavedItem::Value(fresh)));
            assert_eq!(call(ctx, "test.quick", x)?.0, Value::Expr(x));
            assert_eq!(
                ctx.call_named("test.failing", &[Value::Expr(x)])
                    .unwrap_err()
                    .kind,
                ErrorKind::IntegralNotFound
            );
        }
        save(ctx, &items, &SaveOptions::default())
    });
    let destination_cache = cache(destination.path(), &clock);
    let workspace = workspace_with(registry(), &destination_cache);
    run(&workspace, &clock, |ctx| {
        let work = load(ctx, &saved.bytes)?;
        assert_eq!(
            (work.cache_entries, work.cache_entries_imported),
            (inputs.len() * 3, 0)
        );
        let mut symbols = Vec::new();
        for n in inputs {
            let x = ctx.integer(Integer::from_i64(n))?;
            let (fresh, ran) = call(ctx, "test.fresh", x)?;
            assert_eq!(ran, 1);
            assert!(!symbols.contains(&fresh));
            symbols.push(fresh.clone());
            assert_eq!(
                work.get(&n.to_string()),
                Some(&SavedItem::Value(fresh.clone()))
            );
            let (unevaluated, ran) = call(ctx, "test.quick", x)?;
            assert_eq!((unevaluated.clone(), ran), (Value::Expr(x), 1));
            let before = computed();
            let failure = ctx
                .call_named("test.failing", &[Value::Expr(x)])
                .unwrap_err();
            assert_eq!(computed(), before + 1);
            assert_eq!(call(ctx, "test.fresh", x)?, (fresh.clone(), 0));
            assert_eq!(call(ctx, "test.quick", x)?, (unevaluated.clone(), 0));
            let before = computed();
            assert_eq!(
                ctx.call_named("test.failing", &[Value::Expr(x)]),
                Err(failure.clone())
            );
            assert_eq!(computed(), before);
            destination_cache.set_enabled(false);
            assert_eq!(call(ctx, "test.fresh", x)?, (fresh, 1));
            assert_eq!(call(ctx, "test.quick", x)?, (unevaluated, 1));
            assert_eq!(
                ctx.call_named("test.failing", &[Value::Expr(x)]),
                Err(failure)
            );
            destination_cache.set_enabled(true);
        }
        Ok(())
    });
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
fn steps_of_a_failed_inner_call_are_neither_recorded_nor_stored() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    let operations = |workspace: &Workspace| {
        run(workspace, &clock, |ctx| {
            let x = symbol(ctx, "x");
            let (result, recording) = record(ctx, |ctx| call(ctx, "test.survivor", x));
            result?;
            Ok(recording
                .take()
                .iter()
                .map(|step| match step {
                    RecordedStep::Operation(step) => {
                        ctx.registry().operation_name(step.operation).to_owned()
                    }
                    RecordedStep::Construction(_) => "a construction".to_owned(),
                })
                .collect::<Vec<_>>())
        })
    };
    // Without a cache, computed through one, and replayed from it.
    assert_eq!(operations(&Workspace::new(registry())), ["test.survivor"]);
    for _ in 0..2 {
        let workspace = workspace_with(registry(), &cache);
        assert_eq!(operations(&workspace), ["test.survivor"]);
    }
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

#[test]
#[ignore = "slow: restart from disk checkpoints"]
fn a_time_limit_can_resume_completed_steps_after_reopening_the_cache() {
    assert_restart_from_checkpoint(false);
}

#[test]
#[ignore = "slow: reopen and verify an on-disk checkpoint"]
fn raising_the_call_budget_resumes_the_same_disk_checkpoint() {
    assert_restart_from_checkpoint(true);
}

#[test]
#[ignore = "slow: reopen the disk cache and run the same search again"]
fn a_best_form_is_not_a_finished_cache_entry() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let open = || {
        verin_storage::DiskCache::new(CacheConfig {
            minimum_work: Duration::ZERO,
            ..config(directory.path(), &clock)
        })
    };
    let storage = open();
    let workspace = workspace_with(registry(), &storage);
    run(&workspace, &clock, |ctx| {
        let best = symbol(ctx, "x");
        let args = [Value::Expr(best)];
        let partial = ctx.with_call_budget(Some(Duration::from_secs(1)), None, |ctx| {
            ctx.call_named("test.best", &args)
        })?;
        let Value::Expr(partial) = partial else {
            panic!("expected a mathematical value")
        };
        assert_eq!(ctx.force(partial)?, best);
        assert!(ctx.incomplete_best_info(partial)?.is_some());
        Ok(())
    });
    let reopened = open();
    let workspace = workspace_with(registry(), &reopened);
    run(&workspace, &clock, |ctx| {
        let best = symbol(ctx, "x");
        assert_eq!(
            ctx.call_named("test.best", &[Value::Expr(best)])?,
            Value::Expr(best)
        );
        Ok(())
    });
}

fn assert_restart_from_checkpoint(call_budget: bool) {
    use verin_execution::{CancelToken, Clock, EngineMemory, Limits, Run};
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let open = || {
        verin_storage::DiskCache::new(CacheConfig {
            minimum_work: Duration::from_secs(1),
            ..config(directory.path(), &clock)
        })
    };
    let call = |ctx: &Ctx<'_>| ctx.call_named("test.sum", &[Value::Integer(Integer::from_i64(7))]);
    {
        let storage = open();
        let workspace = workspace_with(registry(), &storage);
        let limited = Run::new(
            Limits {
                time_limit: (!call_budget).then_some(Duration::from_secs(3)),
                ..Limits::default()
            },
            Clock::Fake(clock.clone()),
            CancelToken::new(),
            EngineMemory::new(),
            1,
        );
        let before = computed();
        let error = workspace
            .run(Arc::new(Settings::default()), &limited, |ctx| {
                let time = call_budget.then_some(Duration::from_secs(3));
                ctx.with_call_budget(time, None, call)
            })
            .unwrap_err();
        assert!(matches!(error.kind, ErrorKind::Interrupted { .. }));
        assert_eq!(computed() - before, 3);
    }
    let storage = open();
    let workspace = workspace_with(registry(), &storage);
    let before = computed();
    let resumed = run(&workspace, &clock, |ctx| {
        let time = call_budget.then_some(Duration::from_secs(10));
        ctx.with_call_budget(time, None, call)
    });
    assert_eq!(computed() - before, 4);
    assert_eq!(resumed, Value::Integer(Integer::from_i64(28)));
    storage.set_enabled(false);
    let before = computed();
    assert_eq!(run(&workspace, &clock, call), resumed);
    assert_eq!(computed() - before, 7);
}
