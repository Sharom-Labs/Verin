//! Undefined functions at sample points: random polynomials, so the chain
//! rule through `derivative_of` heads and derivatives with respect to calls
//! are checked, and wrong rules refuted.

use crate::engine::*;

use super::{check_derivative, check_derivative_expr, refuted};
use crate::support::*;

fn declare(ctx: &Ctx<'_>) {
    function(ctx, "q", Some(1), "ℂ");
    function(ctx, "f", Some(2), "ℂ");
    function(ctx, "r", Some(1), "ℝ");
}

fn derivatives_check(cases: &[(&str, &str, i64)]) {
    with_ctx(|ctx| {
        declare(ctx);
        for &(input, variable, order) in cases {
            let e = parse(ctx, input);
            let result = derivative_of(ctx, e, variable, order)?;
            let level = check_derivative_expr(ctx, input, variable, order, result)?;
            assert_eq!(level, EvidenceLevel::NumericallyChecked, "{input}");
        }
        Ok(())
    });
}

#[test]
fn a_derivative_of_a_call_checks() {
    derivatives_check(&[("q(t)*t", "t", 1)]);
}

#[test]
fn a_derivative_with_respect_to_a_call_checks() {
    derivatives_check(&[("q(t)**2 + t*q′(t)", "q(t)", 1)]);
}

#[test]
#[ignore = "slow: nested calls and second derivatives at many points"]
fn computed_derivatives_of_calls_check() {
    with_ctx(|ctx| {
        declare(ctx);
        for (input, variable, order) in [
            ("q(t)**2*t", "t", 1),
            ("f(t, t**2) + q(t*q(t))", "t", 1),
            ("q(t)**3", "t", 2),
            ("q(t)**2 + t*q′(t)", "q(t)", 1),
            ("r(x)*x", "x", 1),
        ] {
            let e = parse(ctx, input);
            let result = derivative_of(ctx, e, variable, order)?;
            let level = check_derivative_expr(ctx, input, variable, order, result)?;
            assert_eq!(level, EvidenceLevel::NumericallyChecked, "{input}");
        }
        Ok(())
    });
}

fn all_refuted(wrong: &[(&str, &str, &str)]) {
    with_ctx(|ctx| {
        declare(ctx);
        for &(input, variable, result) in wrong {
            let outcome = check_derivative(ctx, input, variable, 1, result);
            assert!(refuted(outcome.clone()), "{input}: {outcome:?}");
        }
        Ok(())
    });
}

#[test]
fn wrong_chain_rules_are_refuted() {
    // A missing inner factor, the outer derivative at the wrong point, and
    // a wrong order.
    all_refuted(&[
        ("q(t**2)", "t", "q′(t**2)"),
        ("q(t**2)", "t", "2*t*q′(t)"),
        ("q(t)", "t", "q″(t)"),
    ]);
}

#[test]
fn wrong_partials_are_refuted() {
    // The partials swapped, a missing term of the sum over arguments, and a
    // call variable that is not independent.
    all_refuted(&[
        ("f(t, t**2)", "t", "∂₂f(t, t**2) + 2*t*∂₁f(t, t**2)"),
        ("f(t, t**2)", "t", "∂₁f(t, t**2)"),
        ("t*q(t)", "q(t)", "t + q′(t)"),
    ]);
}
