//! Growth at infinity: only functions known to be tame (or whose growth is
//! known) may be compared with exponentials.

use crate::engine::*;

use super::{limit_declared, wrong};
use crate::support::{declare, parse, with_ctx};

const UP: &str = "infinity";
const DOWN: &str = "-infinity";

/// `(input, to, side, answer)`, the variable real.
type Row = (&'static str, &'static str, LimitSide, &'static str);

fn at(rows: &[(&'static str, &'static str, &'static str)]) -> Vec<Row> {
    rows.iter()
        .map(|&(input, to, answer)| (input, to, LimitSide::Both, answer))
        .collect()
}

#[test]
fn hyperbolic_functions_grow_as_exponentials() {
    wrong(&at(&[
        ("sinh(x)*exp(-x)", UP, "1/2"),
        ("cosh(x)/exp(x)", UP, "1/2"),
    ]));
}

#[test]
fn hyperbolic_functions_grow_as_exponentials_below() {
    wrong(&at(&[
        ("sinh(x)*exp(x)", DOWN, "-1/2"),
        ("exp(x)*cosh(x)", DOWN, "1/2"),
    ]));
}

#[test]
fn a_hyperbolic_function_outgrows_its_slower_exponential() {
    wrong(&at(&[("cosh(3*x)*exp(-x)", UP, "∞")]));
}

#[test]
fn powers_of_hyperbolic_functions_outgrow_an_exponential() {
    wrong(&at(&[
        ("sinh(x)^2*exp(-x)", UP, "∞"),
        ("sinh(x^2)*exp(-x)", UP, "∞"),
    ]));
}

#[test]
fn hyperbolic_functions_outgrow_a_slower_exponential() {
    wrong(&at(&[
        ("sinh(2*x)/exp(x)", UP, "∞"),
        ("tanh(x)", DOWN, "-1"),
    ]));
}

#[test]
fn hyperbolic_functions_cancel_exponentials() {
    wrong(&at(&[
        ("exp(x) - 2*sinh(x)", UP, "0"),
        ("exp(x) - cosh(2*x)", UP, "-∞"),
    ]));
}

#[test]
fn a_sum_of_hyperbolic_functions_is_an_exponential() {
    wrong(&at(&[("sinh(x) + cosh(x) - exp(x)", UP, "0")]));
}

#[test]
fn a_difference_of_hyperbolic_functions_decays() {
    wrong(&at(&[("cosh(x) - sinh(x)", UP, "0")]));
}

#[test]
fn hyperbolic_functions_in_other_functions() {
    wrong(&at(&[
        ("(tanh(exp(-x))*sinh(x))^2", UP, "1/4"),
        ("sinh(log(x))/x", UP, "1/2"),
        ("log(cosh(x)) - x", UP, "log(1/2)"),
    ]));
}

#[test]
fn hyperbolic_functions_of_a_pole() {
    wrong(&[
        ("sinh(1/x)*exp(-1/x)", "0", LimitSide::Right, "1/2"),
        ("exp(1/x)*sinh(1/x)", "0", LimitSide::Left, "-1/2"),
    ]);
}

#[test]
fn a_sequence_of_hyperbolic_values() {
    assert_eq!(
        limit_declared(&[("x", "Integers")], "sinh(x)*exp(-x)", UP, LimitSide::Both),
        "1/2"
    );
}

#[test]
fn the_gamma_function_outgrows_an_exponential() {
    wrong(&at(&[("gamma_function(x)*exp(-x)", UP, "∞")]));
}

#[test]
fn the_gamma_function_outgrows_a_faster_exponential() {
    wrong(&at(&[("gamma_function(x)/exp(2*x)", UP, "∞")]));
}

#[test]
fn the_gamma_function_is_outgrown_by_an_exponential_of_a_square() {
    wrong(&at(&[("gamma_function(x)*exp(-x^2)", UP, "0")]));
}

#[test]
fn airy_functions_compare_by_their_growth() {
    wrong(&at(&[
        ("airy_bi(x)*exp(-x)", UP, "∞"),
        ("airy_ai(x)*exp(x)", UP, "0"),
    ]));
}

#[test]
fn error_functions_compare_by_their_growth() {
    wrong(&at(&[
        ("imaginary_error_function(x)*exp(-x)", UP, "∞"),
        ("complementary_error_function(x)*exp(x)", UP, "0"),
    ]));
}

#[test]
fn a_growing_bessel_function_compares_with_an_exponential() {
    wrong(&at(&[
        ("modified_bessel_first_kind(x, 0)*exp(-x)", UP, "0"),
        (
            "modified_bessel_first_kind(x, 0)*exp(-x)*sqrt(x)",
            UP,
            "1/√(2·π)",
        ),
    ]));
}

#[test]
fn a_decaying_bessel_function_cancels_an_exponential() {
    wrong(&at(&[(
        "modified_bessel_second_kind(x, 1)*exp(x)",
        UP,
        "0",
    )]));
}

#[test]
fn a_decaying_bessel_function_loses_to_a_faster_exponential() {
    wrong(&at(&[(
        "modified_bessel_second_kind(x, 1)*exp(2*x)",
        UP,
        "∞",
    )]));
}

#[test]
fn an_exponential_integral_compares_by_its_growth() {
    wrong(&at(&[
        ("exponential_integral(x)*exp(-x)*x", UP, "1"),
        ("exponential_integral(x)*exp(-x)*x", DOWN, "1"),
    ]));
}

#[test]
fn a_logarithmic_integral_compares_by_its_growth() {
    wrong(&at(&[("logarithmic_integral(x)*log(x)/x", UP, "1")]));
}

#[test]
fn functions_with_powers_and_logarithms_for_growth() {
    wrong(&at(&[
        ("polygamma(x, 1)*exp(-x)", UP, "0"),
        ("polygamma(x, 1)*x", UP, "1"),
        ("lambert_w(x, 0)/log(x)", UP, "1"),
    ]));
}

fn undecided(inputs: &[&str]) {
    for input in inputs {
        let got = limit_declared(&[("x", "Reals")], input, UP, LimitSide::Both);
        assert!(got.starts_with("limit("), "{input}: {got}");
    }
}

#[test]
fn a_ratio_with_poles_far_out_is_undecided() {
    undecided(&["exp(-x)/sin(x)", "exp(-x)/cos(x)"]);
}

#[test]
fn a_function_with_poles_far_out_is_undecided() {
    undecided(&["tan(x)*exp(-x)", "gamma_function(-x)*exp(-x)"]);
}

#[test]
fn a_sum_with_zeros_far_out_is_undecided() {
    undecided(&["exp(-x)/(1 + sin(x))", "exp(-x)*log(1 + sin(x))"]);
}

/// `exp(u) - 1` vanishes where `u` does.
#[test]
fn an_exponential_less_one_has_the_zeros_of_its_argument() {
    undecided(&["exp(-2*x)/(exp(exp(-x)*sin(x)) - 1)"]);
}

#[test]
fn an_exponential_less_one_has_the_zeros_of_a_slow_wave() {
    undecided(&["exp(-x)/(exp(sin(log(x))/x) - 1)"]);
}

#[test]
fn a_difference_of_exponentials_has_the_zeros_of_their_arguments() {
    undecided(&["exp(-x)/(exp(x + exp(-x)*sin(x)) - exp(x))"]);
}

/// A factor that tends to a nonzero constant leads although a part of it
/// oscillates.
#[test]
fn an_oscillation_beside_a_constant_keeps_the_growth() {
    wrong(&at(&[
        ("exp(x)*(exp(exp(-x)*sin(x)) + 1)", UP, "∞"),
        ("exp(x)/(exp(-x)*sin(x) - 2)", UP, "-∞"),
    ]));
}

#[test]
fn arctangents_at_infinity() {
    wrong(&at(&[
        ("arctan(x)", UP, "π/2"),
        ("arctan(x)", DOWN, "-π/2"),
        ("x*(arctan(x) - pi/2)", UP, "-1"),
    ]));
}

#[test]
fn inverse_hyperbolic_functions_at_infinity() {
    wrong(&at(&[
        ("arsinh(x) - log(x)", UP, "log(2)"),
        ("arcosh(x) - log(x)", UP, "log(2)"),
    ]));
}

#[test]
fn values_of_gamma_at_shifted_arguments_cancel() {
    wrong(&at(&[
        ("gamma_function(x + 1)/gamma_function(x) - x", UP, "0"),
        ("gamma_function(x + 2)/(x^2*gamma_function(x))", UP, "1"),
        ("log_gamma(x + 1) - log_gamma(x) - log(x)", UP, "0"),
    ]));
}

/// `Ei(x)·x·exp(-x)` is `1 + 1/x + …`, so its power `x` tends to `ℯ`, not
/// to 1.
#[test]
fn an_equivalent_is_not_raised_to_a_varying_power() {
    wrong(&at(&[("(exponential_integral(x)*x*exp(-x))^x", UP, "ℯ")]));
}

/// `log Γ(x)` exceeds its equivalent's logarithm by `1/(12·x)`, so the power
/// `x` of the ratio tends to `exp(1/12)`, not to 1.
#[test]
#[ignore = "slow: several searches before it gives up"]
fn a_varying_power_of_a_gamma_function_is_undecided() {
    undecided(&["(gamma_function(x)*sqrt(x/(2*pi))*exp(x - x*log(x)))^x"]);
}

/// `log(-y) = log(y) + iπ`: the direction of the product tends to the
/// positive real axis.
#[test]
fn the_logarithm_of_a_negative_argument_grows() {
    wrong(&at(&[
        ("log(x)*exp(-x)", DOWN, "∞"),
        ("log(-x)*exp(x)", UP, "∞"),
        ("exp(-x)*(log(-x) + pi*I)", DOWN, "∞"),
        ("log(-x)*x", UP, "∞"),
    ]));
}

/// The leading term of a difference that is zero, which its coefficients don't
/// show, was sought with ever longer series until the memory ran out.
#[test]
#[ignore = "slow: a search up to its limit of work"]
fn a_search_for_a_leading_term_ends() {
    wrong(&at(&[(
        "sin(x) + artanh(1/x + exp(-x)) - (sin(x) + artanh(1/x + exp(-x)))",
        UP,
        "0",
    )]));
}

/// The sign of a constant that repeats its parts: as a tree, the last one has
/// 2³⁰ leaves.
#[test]
fn a_constant_with_repeated_parts_has_a_sign() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let mut c = parse(ctx, "1");
        for _ in 0..30 {
            let (sine, cosine) = (
                ctx.construct_builtin(BuiltinFunction::Sin, &[c])?,
                ctx.construct_builtin(BuiltinFunction::Cos, &[c])?,
            );
            c = ctx.add(sine, cosine)?;
        }
        let options = LimitOptions {
            to: Some(parse(ctx, UP)),
            ..Default::default()
        };
        let limit = ctx.force(ctx.limit(ctx.multiply(c, x)?, x, options)?)?;
        assert_eq!(limit, parse(ctx, UP));
        Ok(())
    });
}
