use std::sync::Arc;

use verin::{Error, ErrorKind, Workspace};
use verin_c::*;

use crate::support::{Session, borrowed};

#[test]
fn a_panic_in_the_engine_becomes_an_internal_error() {
    let _test = verin_test_support::start();
    let context = Context::new(Arc::new(Workspace::new(verin::registry())));
    let status = call(Some(&context), |_| -> Result<(), Error> {
        panic!("deliberate")
    });
    assert_eq!(status, INTERNAL_ERROR);
    let error = context.error();
    assert_eq!(unsafe { verin_error_kind(error) }, 600);
    let message = borrowed(unsafe { verin_error_message(error, std::ptr::null_mut()) });
    assert!(message.contains("a bug in Verin: deliberate"), "{message}");
    // The context still works afterwards.
    assert_eq!(call(Some(&context), |_| Ok(())), OK);
    assert!(context.error().is_null());
}

#[test]
fn a_context_already_in_a_call_refuses_another() {
    let session = Session::new();
    let ctx = session.ctx;
    let context = unsafe { &*ctx };
    let status = call(Some(context), |_| {
        let mut result = 0;
        let inner = unsafe { verin_integer(ctx, 1, &mut result) };
        assert_eq!(inner, USAGE_ERROR);
        Ok(())
    });
    assert_eq!(status, OK);
}

#[test]
fn errors_carry_their_category_kind_and_message() {
    let _test = verin_test_support::start();
    let context = Context::new(Arc::new(Workspace::new(verin::registry())));
    let status = call(Some(&context), |_| {
        Err(Error::new(
            ErrorKind::UnknownName {
                name: "simplfy".into(),
                suggestions: vec!["simplify".into()],
            },
            "there is no operation 'simplfy'",
        ))
    });
    assert_eq!(status, USAGE_ERROR);
    let error = context.error();
    unsafe {
        assert_eq!(verin_error_category(error), USAGE_ERROR);
        assert_eq!(verin_error_kind(error), 507);
        assert_eq!(borrowed(verin_error_kind_name(error)), "UnknownName");
        let mut length = 0;
        assert_eq!(borrowed(verin_error_name(error, &mut length)), "simplfy");
        assert_eq!(length, 7);
        assert_eq!(verin_error_suggestion_count(error), 1);
        assert_eq!(
            borrowed(verin_error_suggestion(error, 0, std::ptr::null_mut())),
            "simplify"
        );
        assert!(verin_error_suggestion(error, 1, std::ptr::null_mut()).is_null());
        assert!(verin_error_parameter(error, std::ptr::null_mut()).is_null());
        assert_eq!(verin_error_condition(error), 0);
    }
}

fn assert_incomplete(session: &Session, result: u64, reason: &str) {
    unsafe {
        let mut description = std::ptr::null_mut();
        assert_eq!(
            verin_describe(
                session.ctx,
                result,
                std::ptr::null(),
                &mut description,
                std::ptr::null_mut()
            ),
            OK
        );
        assert!(borrowed(description).contains(reason));
        verin_text_free(description);
    }
}

#[test]
fn a_tiny_time_limit_is_reached_and_removing_it_works_again() {
    let session = Session::new();
    let x = session.symbol("x");
    unsafe {
        assert_eq!(verin_context_set_time_limit(session.ctx, 1e-9), OK);
        let mut result = 0;
        let status = verin_expand(session.ctx, x, std::ptr::null(), &mut result);
        assert_eq!(status, OK, "{}", session.message());
        assert_eq!(verin_context_set_time_limit(session.ctx, 0.0), OK);
        assert_incomplete(&session, result, "time_limit");
        assert_eq!(
            verin_expand(session.ctx, x, std::ptr::null(), &mut result),
            OK
        );
        let mut observed = 0;
        assert_eq!(verin_evaluate(session.ctx, result, &mut observed), OK);
        assert_eq!(observed, x);
        assert_eq!(verin_context_set_time_limit(session.ctx, -1.0), USAGE_ERROR);
    }
}

#[test]
fn the_engine_memory_limit_is_checked() {
    let session = Session::new();
    let x = session.symbol("x");
    unsafe {
        assert_eq!(verin_context_set_memory_limit_engine(session.ctx, 1), OK);
        let mut result = 0;
        let status = verin_expand(session.ctx, x, std::ptr::null(), &mut result);
        assert_eq!(status, OK);
        assert_eq!(verin_context_set_memory_limit_engine(session.ctx, 0), OK);
        assert_incomplete(&session, result, "memory_limit");
        assert_eq!(verin_context_set_memory_limit(session.ctx, 0), OK);
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn a_workspace_call_reports_the_process_memory_limit_on_its_result() {
    let session = Session::new();
    let x = session.symbol("x");
    let mut result = 0;
    unsafe {
        assert_eq!(verin_context_set_memory_limit(session.ctx, 1), OK);
        assert_eq!(
            verin_expand(session.ctx, x, std::ptr::null(), &mut result),
            OK
        );
        assert_eq!(verin_context_set_memory_limit(session.ctx, 0), OK);
        assert_incomplete(&session, result, "memory_limit");
        assert_eq!(
            verin_expand(session.ctx, x, std::ptr::null(), &mut result),
            OK
        );
        let mut observed = 0;
        assert_eq!(verin_evaluate(session.ctx, result, &mut observed), OK);
        assert_eq!(observed, x);
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn simplify_stops_and_resumes_at_the_shared_process_memory_limit() {
    let session = Session::new();
    let trig = session.parse("sin(x)^2 + cos(x)^2");
    let one = session.integer(1);
    let mut result = 0;
    unsafe {
        assert_eq!(verin_context_set_memory_limit(session.ctx, 1), OK);
        assert_eq!(
            verin_simplify(session.ctx, trig, std::ptr::null(), &mut result),
            OK
        );
        assert_eq!(verin_context_set_memory_limit(session.ctx, 0), OK);
        assert_incomplete(&session, result, "memory_limit");
        let mut resumed = 0;
        assert_eq!(verin_evaluate(session.ctx, result, &mut resumed), OK);
        assert_eq!(resumed, one);
    }
}

#[test]
fn cancelling_with_no_call_running_does_nothing() {
    let session = Session::new();
    assert!(!unsafe { verin_context_cancel(session.ctx) });
    assert!(!unsafe { verin_context_cancel(std::ptr::null_mut()) });
    let x = session.symbol("x");
    assert_ne!(x, 0);
}

/// A call cancelled from another thread stops with `Cancelled`, and the
/// next call on the context runs normally.
#[test]
#[ignore = "slow: runs a computation long enough to cancel from another thread"]
fn a_call_cancelled_from_another_thread_stops() {
    let session = Session::new();
    let big = session.parse("(a + b + c + d + e + f + g + h)^40");
    let mut pending = 0;
    assert_eq!(
        unsafe { verin_expand(session.ctx, big, std::ptr::null(), &mut pending) },
        OK
    );
    let ctx = session.ctx as usize;
    let canceller = std::thread::spawn(move || {
        let ctx = ctx as *mut Context;
        loop {
            if unsafe { verin_context_cancel(ctx) } {
                return;
            }
            std::thread::yield_now();
        }
    });
    let mut result = 0;
    let status = unsafe { verin_evaluate(session.ctx, pending, &mut result) };
    canceller.join().unwrap();
    assert_eq!(status, CANCELLED, "{}", session.message());
    assert_eq!(session.kind(), 303);
    assert_ne!(session.symbol("x"), 0);
}
