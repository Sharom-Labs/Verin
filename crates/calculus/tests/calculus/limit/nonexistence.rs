//! Limits proved not to exist: a value carrying the evidence.

use crate::engine::*;

use super::{limit, limit_declared, limit_in, real_limit};
use crate::support::{declare, text, with_ctx};

#[test]
fn different_one_sided_limits() {
    assert_eq!(
        real_limit("1/x", "0", LimitSide::Both),
        "no_limit(1/x, x, 0, one_sided_limits(-∞, ∞))"
    );
    assert_eq!(
        real_limit("exp(1/x)", "0", LimitSide::Both),
        "no_limit(exp(1/x), x, 0, one_sided_limits(0, ∞))"
    );
}

#[test]
fn oscillation_at_infinity() {
    assert_eq!(
        limit("sin(x)", "infinity"),
        "no_limit(sin(x), x, ∞, oscillation_bounds(-1, 1))"
    );
    assert_eq!(
        limit("cos(x**2 + x)", "-infinity"),
        "no_limit(cos(x² + x), x, -∞, oscillation_bounds(-1, 1))"
    );
}

#[test]
fn oscillation_with_an_exp_log_phase() {
    // The phase must be continuous on a tail as well as unbounded (an
    // exp-log phase is): sin(2π·floor(x)) would be 0 at every step.
    assert_eq!(
        limit("sin(x*log(x))", "infinity"),
        "no_limit(sin(x·log(x)), x, ∞, oscillation_bounds(-1, 1))"
    );
}

#[test]
fn a_sequence_is_never_reported_without_a_limit() {
    // sin(n) at integers: the function's oscillation proves nothing about
    // the sequence, so the answer stays unevaluated.
    assert_eq!(
        limit_declared(&[("x", "Integers")], "sin(x)", "infinity", LimitSide::Both),
        "limit(sin(x), x, ∞)"
    );
}

#[test]
fn across_a_cut_along_a_complex_variable_stays_undecided() {
    // Both real sides give iπ, but from below the axis log tends to -iπ.
    assert_eq!(limit("log(x)", "-1"), "limit(log(x), x, -1)");
}

/// The limits `∓∞` don't show that the problem needs `y ≠ 0`.
#[test]
fn one_sided_evidence_keeps_the_domain_of_the_problem() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let parts = |input: &str| -> Result<[String; 2], Error> {
            let answer = limit_in(ctx, input, "0", LimitSide::Both)?;
            Ok(["no_limit.left", "no_limit.right"].map(|name| {
                match ctx.call_named(name, &[Value::Expr(answer)]).unwrap() {
                    Value::Expr(part) => text(ctx, part),
                    other => panic!("{other:?}"),
                }
            }))
        };
        assert_eq!(parts("1/x + 1/y")?, ["-∞  (y ≠ 0)", "∞  (y ≠ 0)"]);
        assert_eq!(parts("1/x")?, ["-∞", "∞"]);
        Ok(())
    });
}
