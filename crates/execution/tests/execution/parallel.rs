use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use cedar_execution::{Interrupt, InterruptKind, Limits, map_in_order};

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
        Ok(position)
    })
    .unwrap();
    assert_eq!(positions, items);
    assert_eq!(calls.load(Ordering::Relaxed), 100);
}

#[test]
fn tasks_really_run_concurrently() {
    // Positions 0 and 1 each wait for the other: this finishes only if two
    // workers run them at the same time.
    let (run, _, _) = fake_run(Limits::default(), 8);
    let items = [0u8; 16];
    let barrier = Barrier::new(2);
    let result = map_in_order(&run, &items, |position, _| {
        if position < 2 {
            barrier.wait();
        }
        Ok(position)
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
            Ok(*item)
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
        Ok(*item)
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
        Ok(position)
    });
}
