use verin::Value;
use verin_c::*;

use crate::support::{Session, borrowed};

fn call(session: &Session, name: &str, arguments: &[*mut Value]) -> (Status, *mut Value) {
    let pointers: Vec<*const Value> = arguments.iter().map(|&value| value.cast_const()).collect();
    let mut result = std::ptr::null_mut();
    let status = unsafe {
        verin_operation_call(
            session.ctx,
            name.as_ptr().cast(),
            name.len(),
            pointers.as_ptr(),
            pointers.len(),
            &mut result,
        )
    };
    (status, result)
}

#[test]
fn the_generic_entry_matches_the_typed_function() {
    let session = Session::new();
    let e = session.parse("(x + 1)^2");
    unsafe {
        let mut typed = 0;
        assert_eq!(
            verin_expand(session.ctx, e, std::ptr::null(), &mut typed),
            OK
        );
        let argument = verin_value_new_expression(e);
        let (status, result) = call(&session, "expand", &[argument]);
        assert_eq!(status, OK, "{}", session.message());
        let mut generic = 0;
        assert_eq!(verin_value_expression(result, &mut generic), OK);
        let mut observed = 0;
        assert_eq!(verin_evaluate(session.ctx, typed, &mut observed), OK);
        assert_eq!(generic, observed);
        verin_value_free(argument);
        verin_value_free(result);
    }
}

#[test]
fn options_take_their_defaults_and_integers_convert() {
    let session = Session::new();
    let e = session.parse("x^3");
    let x = session.symbol("x");
    unsafe {
        // derivative(expression, variable, order=1): the order left off.
        let arguments = [verin_value_new_expression(e), verin_value_new_expression(x)];
        let (status, first) = call(&session, "derivative", &arguments);
        assert_eq!(status, OK, "{}", session.message());
        let mut result = 0;
        verin_value_expression(first, &mut result);
        assert_eq!(result, session.parse("3*x^2"));
        // An integer expression where an integer is declared.
        let order = verin_value_new_expression(session.integer(2));
        let (status, second) = call(&session, "derivative", &[arguments[0], arguments[1], order]);
        assert_eq!(status, OK, "{}", session.message());
        verin_value_expression(second, &mut result);
        assert_eq!(result, session.parse("6*x"));
        for value in [arguments[0], arguments[1], order, first, second] {
            verin_value_free(value);
        }
    }
}

#[test]
fn wrong_names_counts_and_types_are_usage_errors() {
    let session = Session::new();
    let x = session.symbol("x");
    unsafe {
        let argument = verin_value_new_expression(x);
        let (status, result) = call(&session, "simplfy", &[argument]);
        assert_eq!(status, USAGE_ERROR);
        assert!(result.is_null());
        assert_eq!(session.kind(), 507);
        assert_eq!(
            borrowed(verin_error_suggestion(
                session.error(),
                0,
                std::ptr::null_mut()
            )),
            "simplify"
        );
        let (status, _) = call(&session, "simplify", &[argument, argument]);
        assert_eq!(status, USAGE_ERROR);
        let (status, _) = call(&session, "simplify", &[]);
        assert_eq!(status, USAGE_ERROR);
        let text = verin_value_new_bool(true);
        let (status, _) = call(&session, "simplify", &[text]);
        assert_eq!(status, USAGE_ERROR);
        assert!(
            session.message().contains("expression"),
            "{}",
            session.message()
        );
        let mut form = std::ptr::null_mut();
        verin_value_new_text(c"latx".as_ptr(), NUL_TERMINATED, &mut form);
        let (status, _) = call(&session, "to_text", &[argument, form]);
        assert_eq!(status, USAGE_ERROR);
        assert!(
            session.message().contains("did you mean 'latex'?"),
            "{}",
            session.message()
        );
        for value in [argument, text, form] {
            verin_value_free(value);
        }
    }
}

#[test]
fn every_declared_operation_is_described() {
    let _test = verin_test_support::start();
    let declared = verin::declared_operations();
    assert_eq!(verin_declared_operation_count(), declared.len());
    for (index, name) in declared.iter().enumerate() {
        let mut length = 0;
        let found = unsafe { verin_declared_operation_name(index, &mut length) };
        assert!(!found.is_null());
        // A declared name is a static, NUL-terminated C string. Compare it
        // in place so the test does not charge a String copy to each query.
        let found = unsafe { std::ffi::CStr::from_ptr(found) };
        assert_eq!(found.to_bytes(), name.as_bytes());
        assert_eq!(length, name.len());
    }
    assert!(
        unsafe { verin_declared_operation_name(declared.len(), std::ptr::null_mut()) }.is_null()
    );
}

#[test]
fn parameters_have_names_types_and_defaults() {
    let _test = verin_test_support::start();
    let index = (0..verin_declared_operation_count())
        .find(|&index| {
            borrowed(unsafe { verin_declared_operation_name(index, std::ptr::null_mut()) })
                == "to_text"
        })
        .unwrap();
    unsafe {
        assert_eq!(verin_declared_operation_parameter_count(index), 2);
        assert_eq!(
            borrowed(verin_declared_operation_parameter_name(
                index,
                1,
                std::ptr::null_mut()
            )),
            "form"
        );
        assert_eq!(
            borrowed(verin_declared_operation_parameter_type(
                index,
                1,
                std::ptr::null_mut()
            )),
            "optional[choice[pretty, latex, code, pretty_ascii]]"
        );
        assert_eq!(
            borrowed(verin_declared_operation_result_type(
                index,
                std::ptr::null_mut()
            )),
            "text"
        );
        let mut default = std::ptr::null_mut();
        assert_eq!(
            verin_declared_operation_parameter_default(index, 0, &mut default),
            OK
        );
        assert!(default.is_null(), "a required parameter has no default");
        assert_eq!(
            verin_declared_operation_parameter_default(index, 1, &mut default),
            OK
        );
        assert_eq!(verin_value_kind(default), 8);
        verin_value_free(default);
        assert_eq!(
            verin_declared_operation_parameter_default(index, 2, &mut default),
            USAGE_ERROR
        );
    }
}

#[test]
fn budget_returns_an_expression_or_the_incomplete_status_as_declared() {
    let session = Session::new();
    let expression = session.parse("(x + 1)^2");
    let budget = CallBudget {
        flags: 1,
        time_nanoseconds: 0,
        memory_bytes: 0,
    };
    unsafe {
        let mut result = 0;
        let mut expand = std::mem::MaybeUninit::uninit();
        verin_expand_options_init(expand.as_mut_ptr());
        let mut expand = expand.assume_init();
        expand.budget = &budget;
        assert_eq!(
            verin_expand(session.ctx, expression, &expand, &mut result),
            OK
        );
        let mut complete = true;
        assert_eq!(
            verin_is_complete(session.ctx, result, std::ptr::null(), &mut complete),
            OK
        );
        assert!(!complete);

        let mut output = std::ptr::null_mut();
        let argument = verin_value_new_expression(expression);
        let operation = c"free_symbols";
        assert_eq!(
            verin_operation_call_budgeted(
                session.ctx,
                operation.as_ptr(),
                operation.to_bytes().len(),
                &[argument.cast_const()] as *const _,
                1,
                &budget,
                &mut output
            ),
            INCOMPLETE
        );
        assert!(output.is_null());
        let partial = verin_error_resume(verin_context_error(session.ctx));
        assert_ne!(partial, 0);
        assert_eq!(
            verin_incomplete_parts(session.ctx, partial, std::ptr::null(), &mut output),
            OK
        );
        assert!(!output.is_null());
        verin_value_free(output);
        verin_value_free(argument);
    }
}
