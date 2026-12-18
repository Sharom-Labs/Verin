use std::sync::{Arc, Mutex};
use std::time::Duration;

use verin_execution::{CancelToken, Clock, EngineMemory, FakeClock, Limits, Run};
use verin_kernel::*;

use crate::support::*;

#[test]
fn operations_dispatch_by_exact_name() {
    with_ctx(|ctx| {
        let x = sym(ctx, "x");
        let doubled = ctx.call_named("test.double", &[Value::Expr(x)])?;
        assert_eq!(doubled, Value::Expr(ctx.add(x, x)?));
        let err = ctx
            .call_named("test.dubble", &[Value::Expr(x)])
            .unwrap_err();
        let ErrorKind::UnknownName { suggestions, .. } = err.kind else {
            panic!("expected UnknownName")
        };
        assert!(suggestions.contains(&"test.double".to_string()));
        Ok(())
    });
}

#[test]
fn every_declared_operation_needs_exactly_one_implementation() {
    let missing = builder().finish(&["test.double", "test.spin", "test.absent"]);
    assert!(matches!(missing, Err(RegistrationError::Unimplemented(_))));
    let undeclared = builder().finish(&["test.double"]);
    assert!(matches!(undeclared, Err(RegistrationError::Undeclared(_))));
    let mut duplicate = builder();
    assert!(
        duplicate
            .operation("test.double", |_, _| Ok(Value::Nothing))
            .is_err()
    );
}

#[test]
fn time_limits_interrupt_without_sleeping() {
    let ws = workspace();
    let limits = Limits {
        time_limit: Some(Duration::from_secs(5)),
        ..Limits::default()
    };
    let run = Run::new(
        limits,
        Clock::Fake(FakeClock::new()),
        CancelToken::new(),
        EngineMemory::new(),
        1,
    );
    let err = ws.run(Arc::new(Settings::default()), &run, |ctx| {
        ctx.call_named("test.spin", &[]).unwrap_err()
    });
    assert!(matches!(err.kind, ErrorKind::LimitReached { .. }));
}

/// Collects recorded steps.
#[derive(Default)]
struct Collector(Mutex<Vec<Step>>);

impl Recorder for Collector {
    fn record(&self, step: Step) {
        self.0.lock().unwrap().push(step);
    }
}

#[test]
fn calls_are_recorded_only_while_recording_is_on() {
    with_ctx(|ctx| {
        let x = sym(ctx, "x");
        let collector = Arc::new(Collector::default());
        ctx.with_recorder(collector.clone(), |ctx| {
            ctx.call_named("test.double", &[Value::Expr(x)])
        })?;
        assert!(collector.0.lock().unwrap().is_empty());
        let recording = Arc::new(Settings {
            recording: true,
            ..Settings::default()
        });
        ctx.with_recorder(collector.clone(), |ctx| {
            ctx.with_settings(recording, |ctx| {
                ctx.call_named("test.double", &[Value::Expr(x)])
            })
        })?;
        let steps = collector.0.lock().unwrap();
        assert_eq!(steps.len(), 1);
        assert_eq!(steps[0].operation, ctx.operation("test.double").unwrap());
        assert_eq!(steps[0].output, Value::Expr(ctx.add(x, x)?));
        Ok(())
    });
}

#[test]
fn calls_reject_handles_from_elsewhere() {
    let other = workspace();
    let run = Run::unlimited();
    let foreign = other.run(Arc::new(Settings::default()), &run, |ctx| sym(ctx, "x"));
    with_ctx(|ctx| {
        let error = ctx
            .call_named("test.double", &[Value::List(vec![Value::Expr(foreign)])])
            .unwrap_err();
        assert!(matches!(error.kind, ErrorKind::WorkspaceMismatch));
        Ok(())
    });
}

#[test]
fn unknown_names_without_close_matches_get_no_suggestions() {
    with_ctx(|ctx| {
        let error = ctx.call_named("integrate", &[]).unwrap_err();
        assert!(
            matches!(error.kind, ErrorKind::UnknownName { suggestions, .. } if suggestions.is_empty())
        );
        Ok(())
    });
}

#[test]
fn a_call_budget_stops_only_the_budgeted_dispatch() {
    with_ctx(|ctx| {
        let x = sym(ctx, "x");
        let args = [Value::Expr(x)];
        let result = ctx.with_call_budget(Some(Duration::ZERO), None, |local| {
            local.call_named("test.double", &args)
        });
        assert!(matches!(
            result,
            Err(Error {
                kind: ErrorKind::LimitReached { .. },
                ..
            })
        ));
        assert_eq!(
            ctx.call_named("test.double", &args)?,
            Value::Expr(ctx.add(x, x)?)
        );
        Ok(())
    });
}
