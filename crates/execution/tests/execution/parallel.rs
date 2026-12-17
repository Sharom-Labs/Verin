use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use cedar_execution::{
    Interrupt, InterruptKind, Limits, Run, ThreadBudget, first_in_order, map_in_order,
};

use crate::support::fake_run;

/// An interrupt that records the position it came from.
fn interrupt_at(position: usize) -> Interrupt {
    Interrupt {
        kind: InterruptKind::EngineMemoryLimit {
            limit: position as u64,
            measured: 0,
        },
    }
}

/// A deterministic task: fails at the given positions, otherwise mixes the
/// position into the item.
fn task(failing: &[usize]) -> impl Fn(usize, &u64) -> Result<u64, Interrupt> + Sync + '_ {
    move |position, item| {
        if failing.contains(&position) {
            return Err(interrupt_at(position));
        }
        Ok(item
            .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .rotate_left(position as u32 % 64))
    }
}

#[test]
fn one_and_eight_threads_give_identical_results() {
    let (one, _, _) = fake_run(Limits::default(), 1);
    let (eight, _, _) = fake_run(Limits::default(), 8);
    for length in [0usize, 1, 2, 7, 8, 9, 33, 257] {
        let items: Vec<u64> = (0..length as u64).map(|i| i * i + 3).collect();
        let sequential = map_in_order(&one, &items, task(&[])).unwrap();
        let parallel = map_in_order(&eight, &items, task(&[])).unwrap();
        assert_eq!(sequential.len(), length);
        assert_eq!(sequential, parallel, "length {length}");
    }
}

#[test]
fn the_first_interrupt_by_position_wins() {
    let (one, _, _) = fake_run(Limits::default(), 1);
    let (eight, _, _) = fake_run(Limits::default(), 8);
    let items: Vec<u64> = (0..200).collect();
    for failing in [vec![0], vec![199], vec![150, 37], vec![5, 6, 7, 190]] {
        let first = *failing.iter().min().unwrap();
        let sequential = map_in_order(&one, &items, task(&failing)).unwrap_err();
        let parallel = map_in_order(&eight, &items, task(&failing)).unwrap_err();
        assert_eq!(sequential, interrupt_at(first));
        assert_eq!(parallel, sequential);
    }
}

#[test]
fn every_item_sees_its_own_position() {
    let (run, _, _) = fake_run(Limits::default(), 8);
    let items: Vec<usize> = (0..100).collect();
    let calls = AtomicUsize::new(0);
    let positions = map_in_order(&run, &items, |position, item| {
        assert_eq!(position, *item);
        calls.fetch_add(1, Ordering::Relaxed);
        Ok::<_, Interrupt>(position)
    })
    .unwrap();
    assert_eq!(positions, items);
    assert_eq!(calls.load(Ordering::Relaxed), 100);
}

#[test]
fn tasks_really_run_concurrently() {
    // Positions 0 and 1 each wait for the other: this finishes only if two
    // workers run them at the same time.
    // Its own budget, so other tests' maps cannot take the helpers.
    let (run, _, _) = fake_run(Limits::default(), 8);
    let items = [0u8; 16];
    let barrier = Barrier::new(2);
    let result = ThreadBudget::new(7).map_in_order(&run, &items, |position, _| {
        if position < 2 {
            barrier.wait();
        }
        Ok::<_, Interrupt>(position)
    });
    assert_eq!(result.unwrap(), (0..16).collect::<Vec<_>>());
}

#[test]
fn an_expired_run_interrupts_before_any_task() {
    let limits = Limits {
        time_limit: Some(Duration::from_secs(1)),
        ..Limits::default()
    };
    for threads in [1, 8] {
        let (run, clock, _) = fake_run(limits, threads);
        clock.advance(Duration::from_secs(1));
        let calls = AtomicUsize::new(0);
        let result = map_in_order(&run, &[1, 2, 3], |_, item: &i32| {
            calls.fetch_add(1, Ordering::Relaxed);
            Ok::<_, Interrupt>(*item)
        });
        assert!(matches!(
            result.unwrap_err().kind,
            InterruptKind::TimeLimit { .. }
        ));
        assert_eq!(calls.load(Ordering::Relaxed), 0);
    }
}

#[test]
fn cancellation_stops_the_map() {
    let (run, _, cancel) = fake_run(Limits::default(), 8);
    let items: Vec<u32> = (0..64).collect();
    let result = map_in_order(&run, &items, |position, item| {
        if position == 10 {
            cancel.cancel();
        }
        Ok::<_, Interrupt>(*item)
    });
    // Cancellation is observed at a later checkpoint: whichever position
    // sees it first, the map reports `Cancelled`.
    assert_eq!(result.unwrap_err().kind, InterruptKind::Cancelled);
}

#[test]
#[should_panic(expected = "task panicked")]
fn a_panicking_task_propagates() {
    let (run, _, _) = fake_run(Limits::default(), 8);
    let items = [0u8; 32];
    let _ = map_in_order(&run, &items, |position, _| {
        if position == 20 {
            panic!("task panicked");
        }
        Ok::<_, Interrupt>(position)
    });
}

/// An error type of the caller's own: failures that are not interrupts.
#[derive(Debug, PartialEq)]
enum Failure {
    At(usize),
    Interrupted(Interrupt),
}

impl From<Interrupt> for Failure {
    fn from(interrupt: Interrupt) -> Failure {
        Failure::Interrupted(interrupt)
    }
}

#[test]
fn the_first_error_by_position_wins() {
    let budget = ThreadBudget::new(7);
    let items: Vec<usize> = (0..100).collect();
    for threads in [1, 2, 8] {
        let (run, _, _) = fake_run(Limits::default(), threads);
        for failing in [vec![99], vec![3, 70], vec![50, 49, 51]] {
            let result = budget.map_in_order(&run, &items, |position, _| {
                if failing.contains(&position) {
                    Err(Failure::At(position))
                } else {
                    Ok(position)
                }
            });
            let first = *failing.iter().min().unwrap();
            assert_eq!(result, Err(Failure::At(first)), "{threads} threads");
        }
    }
}

/// What [`search`] finds: the position and its value.
type Found = Result<Option<(usize, usize)>, Failure>;

/// A search over 40 items with the given outcomes: `Some(true)` finds,
/// `Some(false)` fails, `None` goes on.
fn search(budget: &ThreadBudget, run: &Run, outcomes: &[(usize, bool)]) -> Found {
    let items: Vec<usize> = (0..40).collect();
    budget.first_in_order(run, &items, |_, position, item| {
        match outcomes.iter().find(|(at, _)| at == item) {
            Some((_, true)) => Ok(Some(position * 10)),
            Some((_, false)) => Err(Failure::At(position)),
            None => Ok(None),
        }
    })
}

#[test]
fn the_first_success_by_position_wins() {
    let budget = ThreadBudget::new(7);
    let cases: [(&[(usize, bool)], Found); 6] = [
        (&[], Ok(None)),
        (&[(39, true)], Ok(Some((39, 390)))),
        (&[(30, true), (5, true), (20, true)], Ok(Some((5, 50)))),
        (&[(7, true), (8, false)], Ok(Some((7, 70)))),
        (&[(7, false), (8, true)], Err(Failure::At(7))),
        (&[(12, false), (3, false)], Err(Failure::At(3))),
    ];
    for threads in [1, 4] {
        let (run, _, _) = fake_run(Limits::default(), threads);
        for (outcomes, expected) in &cases {
            assert_eq!(
                &search(&budget, &run, outcomes),
                expected,
                "{threads} threads"
            );
        }
    }
}

#[test]
fn later_candidates_are_stopped_once_an_earlier_one_succeeds() {
    // Every candidate after the first runs until its run is stopped: the
    // search ends only because finding position 0 stops them.
    let budget = ThreadBudget::new(7);
    let (run, _, _) = fake_run(Limits::default(), 8);
    let items = [0u8; 8];
    let found = budget.first_in_order(&run, &items, |run, position, _| {
        if position == 0 {
            return Ok(Some("first"));
        }
        loop {
            run.check()?;
            std::thread::yield_now();
        }
    });
    assert_eq!(found, Ok::<_, Interrupt>(Some((0, "first"))));
}

#[test]
#[ignore = "slow: nested maps start threads many times"]
fn nested_maps_stay_within_the_budget() {
    let budget = ThreadBudget::new(3);
    let (run, _, _) = fake_run(Limits::default(), 8);
    let active = AtomicUsize::new(0);
    let most = AtomicUsize::new(0);
    let outer: Vec<usize> = (0..4).collect();
    let inner: Vec<usize> = (0..4).collect();
    let sums = budget
        .map_in_order(&run, &outer, |_, &a| {
            let products = budget.map_in_order(&run, &inner, |_, &b| {
                let now = active.fetch_add(1, Ordering::SeqCst) + 1;
                most.fetch_max(now, Ordering::SeqCst);
                for _ in 0..4 {
                    std::thread::yield_now();
                }
                active.fetch_sub(1, Ordering::SeqCst);
                Ok::<_, Interrupt>(a * b)
            })?;
            Ok::<_, Interrupt>(products.iter().sum::<usize>())
        })
        .unwrap();
    assert_eq!(sums, (0..4).map(|a| a * 6).collect::<Vec<_>>());
    // The callers' own thread and three helpers, however maps nest.
    assert!(most.load(Ordering::SeqCst) <= 4, "{most:?} at once");
    assert_eq!(budget.available(), budget.limit());
}

#[test]
fn helpers_return_to_the_budget_after_a_panic() {
    let budget = ThreadBudget::new(3);
    let (run, _, _) = fake_run(Limits::default(), 4);
    let items = [0u8; 16];
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        budget.map_in_order(&run, &items, |position, _| {
            if position == 9 {
                panic!("task panicked");
            }
            Ok::<_, Interrupt>(position)
        })
    }));
    assert!(result.is_err());
    assert_eq!(budget.available(), 3);
}

#[test]
fn an_empty_budget_runs_on_the_callers_thread() {
    let budget = ThreadBudget::new(0);
    let (run, _, _) = fake_run(Limits::default(), 8);
    let caller = std::thread::current().id();
    let items: Vec<u32> = (0..32).collect();
    let doubled = budget
        .map_in_order(&run, &items, |_, item| {
            assert_eq!(std::thread::current().id(), caller);
            Ok::<_, Interrupt>(item * 2)
        })
        .unwrap();
    assert_eq!(doubled, (0..32).map(|i| i * 2).collect::<Vec<_>>());
}

#[test]
fn the_process_budget_searches_like_a_loop() {
    let items: Vec<u32> = (0..50).collect();
    for threads in [1, 2] {
        let (run, _, _) = fake_run(Limits::default(), threads);
        let found = first_in_order(&run, &items, |_, _, &item| {
            Ok::<_, Interrupt>((item * item > 200).then_some(item))
        });
        assert_eq!(found, Ok(Some((15, 15))), "{threads} threads");
    }
}
