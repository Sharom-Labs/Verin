//! Exp-log functions.

use verin_calculus::asymptotics::{Answer, Approach, Remainder};

use super::{at_infinity, complete, equal, expansion, refused};
use crate::engine::*;
use crate::support::{declare, parse, with_ctx};

#[test]
fn a_power_series_comes_before_an_exponential() {
    at_infinity("1/(1 - 1/x - exp(-x))", &["1", "1/x", "1/x^2"], "1/x^3");
}

/// `exp(x)·(exp(1/x - exp(-x)) - exp(1/x))`: no finite number of powers of
/// `1/x` shows the difference (Gruntz's thesis, example 8.1).
#[test]
fn terms_beyond_all_orders_are_kept() {
    at_infinity(
        "exp(x)*(exp(1/x - exp(-x)) - exp(1/x))",
        &["-1", "-1/x", "-1/(2*x^2)"],
        "1/x^3",
    );
}

#[test]
fn iterated_logarithms_are_in_the_scale() {
    at_infinity(
        "log(log(x^2 + 1))",
        &["log(log(x))", "log(2)", "1/(2*x^2*log(x))"],
        "1/(x^4*log(x))",
    );
}

#[test]
fn a_finite_sum_has_no_remainder() {
    at_infinity(
        "exp(x^2 + x) + log(x)*x + 3",
        &["exp(x^2 + x)", "x*log(x)", "3"],
        "0",
    );
}

/// `x^(1 + 1/x) = x·exp(log(x)/x)`.
#[test]
fn powers_with_a_variable_exponent() {
    at_infinity(
        "x^(1 + 1/x)",
        &["x", "log(x)", "log(x)^2/(2*x)"],
        "log(x)^3/x^2",
    );
}

#[test]
fn an_expansion_at_a_finite_point() {
    with_ctx(|ctx| {
        let zero = parse(ctx, "0");
        let found = complete(expansion(ctx, "x^x", Approach::FromRight(zero), 3));
        for (term, expected) in found
            .terms
            .iter()
            .zip(["1", "-x*log(1/x)", "x^2*log(1/x)^2/2"])
        {
            let product = ctx.multiply(term.coefficient, term.monomial)?;
            assert!(equal(ctx, product, parse(ctx, expected)), "{expected}");
        }
        assert_eq!(found.terms.len(), 3);
        Ok(())
    });
}

/// The sine's argument has parts of different speed.
#[test]
fn a_sine_of_a_small_argument() {
    at_infinity(
        "sin(1/x + exp(-x)) - sin(1/x)",
        &["1/exp(x)", "-1/(2*x^2*exp(x))"],
        "1/(x^4*exp(x))",
    );
}

#[test]
fn a_coefficient_with_a_parameter_states_its_condition() {
    with_ctx(|ctx| {
        declare(ctx, &[("a", "Reals")]);
        let found = complete(expansion(ctx, "1/(a*x + 1)", Approach::Infinity, 2));
        let product = ctx.multiply(found.terms[0].coefficient, found.terms[0].monomial)?;
        assert!(equal(ctx, product, parse(ctx, "1/(a*x)")));
        assert!(found.conditions.contains(&parse(ctx, "a != 0")));
        Ok(())
    });
}

/// The reader multiplies `a` and `1/a`; the input is undefined at `a = 0`.
#[test]
fn a_canceled_parameter_keeps_its_condition() {
    with_ctx(|ctx| {
        declare(ctx, &[("a", "Reals")]);
        let found = complete(expansion(ctx, "(x/a + 1)*(a/x + 2)", Approach::Infinity, 3));
        assert_eq!(found.remainder, Remainder::Zero);
        assert!(found.conditions.contains(&parse(ctx, "a != 0")));
        Ok(())
    });
}

#[test]
fn what_is_undecided_is_refused() {
    // The sign of the parameter decides the scale.
    with_ctx(|ctx| {
        declare(ctx, &[("a", "Reals")]);
        let answer = expansion(ctx, "exp(a*x) + 1", Approach::Infinity, 2);
        assert!(matches!(answer, Answer::Incomplete { .. }), "{answer:?}");
        Ok(())
    });
    for input in [
        // No rational ratio of log 3 and log 5.
        "1/(3^x + 5^x)",
        "sin(x)",
        "1/sin(x)",
        "log(-x)",
        "exp(I*x)",
        // Zero in disguise: dividing by it would be wrong.
        "1/(x*(sin(1)^2 + cos(1)^2 - 1) + 1/x^200)",
    ] {
        refused(input);
    }
}

#[test]
fn invalid_input_raises() {
    with_ctx(|ctx| {
        let (e, x) = (parse(ctx, "x"), parse(ctx, "x"));
        for (variable, count) in [(parse(ctx, "x + 1"), 3), (x, 0), (x, 1_000)] {
            let result = verin_calculus::asymptotics::asymptotic_expansion(
                ctx,
                e,
                variable,
                Approach::Infinity,
                count,
            );
            assert!(matches!(
                result.unwrap_err().kind,
                ErrorKind::InvalidArgument { .. }
            ));
        }
        Ok(())
    });
}
