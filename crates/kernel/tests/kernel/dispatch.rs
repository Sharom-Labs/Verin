use std::sync::Arc;
use std::time::Duration;

use cedar_execution::{CancelToken, Clock, EngineMemory, FakeClock, Limits, Run};
use cedar_kernel::*;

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
