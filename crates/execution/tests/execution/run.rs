use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use verin_execution::{
    CancelToken, Clock, DEFAULT_THREADS, EngineMemory, InterruptKind, Limits, Run,
};

use crate::support::{fake_run, seconds};

#[test]
fn an_unlimited_run_never_interrupts() {
    let run = Run::unlimited();
    assert_eq!(run.check(), Ok(()));
    assert_eq!(run.threads(), DEFAULT_THREADS);
    assert_eq!(run.limits(), &Limits::default());
}

#[test]
fn thread_count_is_at_least_one() {
    let (run, _, _) = fake_run(Limits::default(), 0);
    assert_eq!(run.threads(), 1);
}

#[test]
fn time_limit_takes_effect_at_the_limit() {
    let limits = Limits {
        time_limit: Some(seconds(5)),
        ..Limits::default()
    };
    let (run, clock, _) = fake_run(limits, 1);
    clock.advance(seconds(4));
    assert_eq!(run.check(), Ok(()));
    clock.advance(seconds(1));
    let interrupt = run.check().unwrap_err();
    assert_eq!(
        interrupt.kind,
        InterruptKind::TimeLimit {
            limit: seconds(5),
            elapsed: seconds(5)
        }
    );
}

#[test]
fn cancellation_reaches_every_clone() {
    let (run, _, cancel) = fake_run(Limits::default(), 1);
    let clone = run.clone();
    assert_eq!(clone.check(), Ok(()));
    cancel.cancel();
    assert!(cancel.is_cancelled());
    assert_eq!(run.check().unwrap_err().kind, InterruptKind::Cancelled);
    assert_eq!(clone.check().unwrap_err().kind, InterruptKind::Cancelled);
}

#[test]
fn a_token_from_a_shared_flag_follows_the_flag() {
    let flag = Arc::new(AtomicBool::new(false));
    let token = CancelToken::from_flag(flag.clone());
    let run = Run::new(
        Limits::default(),
        Clock::system(),
        token.clone(),
        EngineMemory::new(),
        1,
    );
    assert_eq!(run.check(), Ok(()));
    flag.store(true, Ordering::SeqCst);
    assert!(token.is_cancelled());
    assert_eq!(run.check().unwrap_err().kind, InterruptKind::Cancelled);
    flag.store(false, Ordering::SeqCst);
    assert_eq!(run.check(), Ok(()));
}

#[test]
fn cancellation_wins_over_an_expired_time_limit() {
    let limits = Limits {
        time_limit: Some(seconds(1)),
        ..Limits::default()
    };
    let (run, clock, cancel) = fake_run(limits, 1);
    clock.advance(seconds(2));
    cancel.cancel();
    assert_eq!(run.check().unwrap_err().kind, InterruptKind::Cancelled);
}

#[test]
fn engine_memory_limit_counts_accounted_bytes() {
    let limits = Limits {
        memory_limit_engine: Some(1000),
        ..Limits::default()
    };
    let (run, _, _) = fake_run(limits, 1);
    run.engine_memory().allocate(1000);
    assert_eq!(run.check(), Ok(()));
    run.engine_memory().allocate(1);
    let interrupt = run.check().unwrap_err();
    assert_eq!(
        interrupt.kind,
        InterruptKind::EngineMemoryLimit {
            limit: 1000,
            measured: 1001
        }
    );
    run.engine_memory().release(1001);
    assert_eq!(run.check(), Ok(()));
}

#[test]
fn process_memory_limit_uses_the_sampled_resident_size() {
    let tiny = Limits {
        memory_limit: Some(1),
        ..Limits::default()
    };
    let (run, _, _) = fake_run(tiny, 1);
    if cfg!(any(target_os = "linux", target_os = "macos")) {
        let interrupt = run.check().unwrap_err();
        assert!(matches!(
            interrupt.kind,
            InterruptKind::MemoryLimit { limit: 1, .. }
        ));
    } else {
        // Not measurable on this platform: the limit cannot take effect.
        assert_eq!(run.check(), Ok(()));
    }
    let generous = Limits {
        memory_limit: Some(u64::MAX),
        ..Limits::default()
    };
    let (run, _, _) = fake_run(generous, 1);
    assert_eq!(run.check(), Ok(()));
}

#[test]
fn a_child_stops_on_its_own_or_with_its_parent() {
    let (run, _, cancel) = fake_run(Limits::default(), 2);
    let (child, stop) = run.child();
    let (grandchild, _) = child.child();
    assert_eq!(child.threads(), 2);
    stop.cancel();
    assert_eq!(child.check().unwrap_err().kind, InterruptKind::Cancelled);
    assert_eq!(
        grandchild.check().unwrap_err().kind,
        InterruptKind::Cancelled
    );
    assert_eq!(run.check(), Ok(()));
    let (other, _) = run.child();
    cancel.cancel();
    assert_eq!(other.check().unwrap_err().kind, InterruptKind::Cancelled);
}

#[test]
fn an_operation_memory_budget_preserves_the_parent_run_and_cancellation() {
    let (parent, _, cancel) = fake_run(Limits::default(), 1);
    let scoped = parent.within_budget(None, Some(1));
    parent.engine_memory().allocate(2);
    assert_eq!(parent.check(), Ok(()));
    assert_eq!(
        scoped.check().unwrap_err().kind,
        InterruptKind::EngineMemoryLimit {
            limit: 1,
            measured: 2
        }
    );
    cancel.cancel();
    assert_eq!(scoped.check().unwrap_err().kind, InterruptKind::Cancelled);
}

#[test]
fn an_operation_budget_cannot_extend_an_inherited_deadline() {
    let (parent, clock, _) = fake_run(
        Limits {
            time_limit: Some(seconds(5)),
            ..Limits::default()
        },
        1,
    );
    clock.advance(seconds(3));
    let scoped = parent.within_budget(Some(seconds(4)), None);
    let shorter = parent.within_budget(Some(seconds(1)), None);
    clock.advance(seconds(1));
    assert_eq!(scoped.check(), Ok(()));
    assert!(matches!(
        shorter.check().unwrap_err().kind,
        InterruptKind::TimeLimit { .. }
    ));
    clock.advance(seconds(1));
    assert!(matches!(
        scoped.check().unwrap_err().kind,
        InterruptKind::TimeLimit { .. }
    ));
}
