//! Parameters that must not vanish: the condition goes with the answer, also
//! when the answer itself does not mention the parameter.

use crate::engine::*;

use super::limit_declared;

fn with_parameter(input: &str, to: &str, side: LimitSide) -> String {
    limit_declared(&[("x", "Reals"), ("s", "Reals")], input, to, side)
}

/// `value` where `s ≠ 0`, and nothing said otherwise.
fn holds_off_zero(input: &str, to: &str, side: LimitSide, value: &str) {
    let got = with_parameter(input, to, side);
    let prefix = format!("Piecewise(({value}, s ≠ 0), otherwise=limit(");
    assert!(got.starts_with(&prefix), "{input}: {got}");
}

#[test]
fn a_leading_coefficient_of_a_series() {
    holds_off_zero("1/(s*x + 1)", "infinity", LimitSide::Both, "0");
    holds_off_zero("(x + 1)/(s*x^2 + 1)", "infinity", LimitSide::Both, "0");
    holds_off_zero("x^2/(s*x + x^2)", "0", LimitSide::Both, "0");
}

#[test]
fn a_leading_coefficient_among_exponentials() {
    holds_off_zero("1/(s*exp(x) + 1)", "infinity", LimitSide::Both, "0");
}

#[test]
fn a_leading_coefficient_of_an_exponential_under_a_root() {
    holds_off_zero("(1 + s^2*exp(x))^(1/x)", "infinity", LimitSide::Both, "ℯ");
}

#[test]
fn a_leading_coefficient_of_an_exponential_in_a_logarithm() {
    holds_off_zero("log(1 + s^2*exp(x))/x", "infinity", LimitSide::Both, "1");
}

#[test]
fn a_condition_the_value_states_is_not_repeated() {
    assert_eq!(
        with_parameter("(x + 1)/(s*x + 1)", "infinity", LimitSide::Both),
        "1/s"
    );
}

#[test]
fn a_guard_of_the_input_keeps_its_parameter() {
    let got = with_parameter("s*x/(s*x)", "infinity", LimitSide::Both);
    assert_eq!(got, "1  (s ≠ 0)");
}

/// The coefficient of `x` is zero for every `s`: `0 where it isn't zero`
/// would say nothing.
#[test]
fn a_coefficient_that_is_zero_in_disguise_is_undecided() {
    let input = "1/(1 + x*(sin(s)^2 + cos(s)^2 - 1))";
    let got = with_parameter(input, "infinity", LimitSide::Both);
    assert!(got.starts_with("limit("), "{got}");
}

#[test]
fn a_coefficient_with_a_factor_that_is_zero_in_disguise_is_undecided() {
    let input = "1/(1 + x*s*(sin(s)^2 + cos(s)^2 - 1))";
    let got = with_parameter(input, "infinity", LimitSide::Both);
    assert!(got.starts_with("limit("), "{got}");
}

/// The zeros of `sin(x)`, where the input is undefined, accumulate at `∞`.
#[test]
fn a_guard_that_fails_arbitrarily_far_out_is_undecided() {
    let got = with_parameter("sin(x)/sin(x)", "infinity", LimitSide::Both);
    assert!(got.contains("limit("), "{got}");
}

/// `log(s + x)/log(x)` is `1` for `s = 0`.
#[test]
fn the_argument_of_a_logarithm() {
    holds_off_zero("log(s^2 + x)/log(x)", "0", LimitSide::Right, "0");
}

#[test]
fn a_nonzero_complex_constant_needs_no_condition() {
    for input in [
        "1/((1 + I)*x + 1)",
        "1/((sqrt(2) + I)*x + 1)",
        "1/((exp(I) - 1)*x + 1)",
        "1/((1 + I)*exp(x) + 1)",
    ] {
        let got = with_parameter(input, "infinity", LimitSide::Both);
        assert_eq!(got, "0", "{input}");
    }
}

/// A coefficient that is zero can't be a condition.
fn is_undecided(input: &str) {
    let got = with_parameter(input, "infinity", LimitSide::Both);
    assert!(got.starts_with("limit("), "{got}");
}

#[test]
fn a_parameter_times_a_zero_in_disguise_is_undecided() {
    is_undecided("1/((exp(I) - cos(1) - I*sin(1))*s*x + 1)");
}

#[test]
#[ignore = "slow: encloses a zero at every precision"]
fn a_complex_constant_that_is_zero_in_disguise_is_undecided() {
    is_undecided("1/((exp(I) - cos(1) - I*sin(1))*x + 1)");
}

/// The guard `exp(s·x) - 1 ≠ 0` holds near `∞` for each sign of `s`.
#[test]
fn a_guard_that_needs_the_sign_of_a_parameter_splits() {
    let input = "x*(exp(s*x) - 1)/(exp(s*x) - 1)";
    let got = with_parameter(input, "infinity", LimitSide::Both);
    assert_eq!(got, "Piecewise((∞, s > 0 ∨ s < 0))");
}

/// The input or its point has no value at `s = 0`, so there is no limit.
#[test]
fn a_parameter_that_the_limit_loses_stays_nonzero() {
    for (input, to, limit) in [
        ("log(s)/x", "infinity", "0"),
        ("2", "1/s", "2"),
        ("1/x^2 + 1/s", "0", "∞"),
    ] {
        let got = with_parameter(input, to, LimitSide::Both);
        assert_eq!(got, format!("{limit}  (s ≠ 0)"), "{input}");
    }
    // Every case says so itself.
    assert_eq!(
        with_parameter("x/s", "0", LimitSide::Both),
        "Piecewise(((0  (s ≠ 0)), s ≠ 0), otherwise=limit(x/s, x, 0))"
    );
    assert_eq!(with_parameter("x", "1/s", LimitSide::Both), "1/s");
}
