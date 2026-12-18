//! The generated typed functions: options structs, choices, lazy forms,
//! and each shape of argument and result.

use std::mem::MaybeUninit;

use verin_c::*;

use crate::support::{Session, take_text};

#[test]
fn options_start_from_their_init_function() {
    let session = Session::new();
    let e = session.parse("x^3");
    let x = session.symbol("x");
    let mut result = 0;
    unsafe {
        let mut options = MaybeUninit::<verin_derivative_options>::uninit();
        verin_derivative_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        assert_eq!(options.order, 1);
        options.order = 2;
        assert_eq!(
            verin_derivative(session.ctx, e, x, &options, &mut result),
            OK
        );
        assert_eq!(result, session.parse("6*x"));
        // NULL options are the defaults.
        assert_eq!(
            verin_derivative(session.ctx, e, x, std::ptr::null(), &mut result),
            OK
        );
        assert_eq!(result, session.parse("3*x^2"));
        // A program built against an older header passes a shorter struct:
        // the fields it lacks keep their defaults.
        options.size = size_of::<usize>();
        assert_eq!(
            verin_derivative(session.ctx, e, x, &options, &mut result),
            OK
        );
        assert_eq!(result, session.parse("3*x^2"));
    }
}

#[test]
fn choices_are_numbered_constants() {
    let session = Session::new();
    let e = session.parse("x^2");
    let mut options = MaybeUninit::<verin_to_text_options>::uninit();
    let mut text = std::ptr::null_mut();
    let mut length = 0;
    unsafe {
        verin_to_text_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        assert_eq!(options.form, 0, "absent");
        options.form = 2; // VERIN_TO_TEXT_FORM_LATEX
        assert_eq!(
            verin_to_text(session.ctx, e, &options, &mut text, &mut length),
            OK
        );
        assert_eq!(take_text(text, length), "x^{2}");
        options.form = 9;
        assert_eq!(
            verin_to_text(session.ctx, e, &options, &mut text, &mut length),
            USAGE_ERROR
        );
        assert!(text.is_null());
        assert!(
            session.message().contains("VERIN_TO_TEXT_FORM_"),
            "{}",
            session.message()
        );
    }
}

#[test]
fn the_lazy_form_returns_a_pending_value() {
    let session = Session::new();
    let e = session.parse("x^3");
    let x = session.symbol("x");
    let mut pending = 0;
    unsafe {
        assert_eq!(
            verin_derivative_lazy(session.ctx, e, x, std::ptr::null(), &mut pending),
            OK
        );
    }
    assert_eq!(session.text(pending), "3·x²");
}

#[test]
fn integer_arguments_and_results() {
    let session = Session::new();
    let m = session.parse("matrix((1, 2), (3, 4))");
    let mut result = 0;
    unsafe {
        assert_eq!(
            verin_entry(session.ctx, m, 1, 0, std::ptr::null(), &mut result),
            OK
        );
        assert_eq!(result, session.integer(3));
        let p = session.parse("x^5 + x");
        let x = verin_value_new_expression(session.symbol("x"));
        let mut variables = std::ptr::null_mut();
        verin_value_new_list(&x.cast_const(), 1, &mut variables);
        assert_eq!(
            verin_degree(session.ctx, p, variables, std::ptr::null(), &mut result),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(
            result,
            session.integer(5),
            "an integer result is an integer expression"
        );
        verin_value_free(x);
        verin_value_free(variables);
    }
}

#[test]
fn list_results_and_mapping_arguments_are_values() {
    let session = Session::new();
    let e = session.parse("x + y");
    unsafe {
        let mut symbols = std::ptr::null_mut();
        assert_eq!(
            verin_free_symbols(session.ctx, e, std::ptr::null(), &mut symbols),
            OK
        );
        assert_eq!(verin_value_list_length(symbols), 2);
        verin_value_free(symbols);

        // substitute(x + y, {x: 2})
        let from = verin_value_new_expression(session.symbol("x"));
        let to = verin_value_new_integer(2);
        let mut pair = std::ptr::null_mut();
        verin_value_new_list([from.cast_const(), to.cast_const()].as_ptr(), 2, &mut pair);
        let mut mapping = std::ptr::null_mut();
        verin_value_new_list(&pair.cast_const(), 1, &mut mapping);
        let mut result = 0;
        assert_eq!(
            verin_substitute(session.ctx, e, mapping, std::ptr::null(), &mut result),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(result, session.parse("y + 2"));
        assert_eq!(
            verin_substitute(
                session.ctx,
                e,
                std::ptr::null(),
                std::ptr::null(),
                &mut result
            ),
            USAGE_ERROR
        );
        for value in [from, to, pair, mapping] {
            verin_value_free(value);
        }
    }
}

#[test]
fn operators_apply_and_compose_through_the_c_api() {
    let session = Session::new();
    let identity = session.parse("(#1 ↦ #1)");
    let f = session.parse("(#1 ↦ #1^2)");
    let (mut operator, mut square, mut output) = (0, 0, 0);
    let mut linear = 0;
    unsafe {
        assert_eq!(
            verin_operator_from_formula(session.ctx, identity, std::ptr::null(), &mut operator),
            OK
        );
        assert_eq!(
            verin_multiply(session.ctx, operator, operator, &mut square),
            OK
        );
        assert_eq!(
            verin_operator_apply(session.ctx, square, f, std::ptr::null(), &mut output),
            OK
        );
        assert_eq!(output, f);
        assert_eq!(
            verin_operator_is_linear(session.ctx, square, std::ptr::null(), &mut linear),
            OK
        );
        assert_eq!(linear, 1);
    }
}

#[test]
fn system_and_affine_unit_targets_work_from_c() {
    let session = Session::new();
    let value = session.parse("3 [km]");
    let (mut si, mut output) = (std::ptr::null_mut(), 0);
    unsafe {
        assert_eq!(verin_value_new_text(c"si".as_ptr(), 2, &mut si), OK);
        let status = verin_convert_units(session.ctx, value, si, std::ptr::null(), &mut output);
        verin_value_free(si);
        assert_eq!(status, OK, "{}", session.message());
        assert_eq!(output, session.parse("3000 [m]"));
        let celsius = session.parse("[celsius]");
        let mut absolute = 0;
        let number = session.integer(20);
        assert_eq!(
            verin_temperature_at(
                session.ctx,
                celsius,
                number,
                std::ptr::null(),
                &mut absolute
            ),
            OK
        );
        let target = verin_value_new_expression(celsius);
        let status =
            verin_convert_units(session.ctx, absolute, target, std::ptr::null(), &mut output);
        verin_value_free(target);
        assert_eq!(status, OK, "{}", session.message());
        assert_eq!(session.text(output), "20 °C");
    }
}
