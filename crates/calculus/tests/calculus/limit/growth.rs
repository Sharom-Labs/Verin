//! Growth at infinity: only functions known to be tame (or whose growth is
//! known) may be compared with exponentials.

use crate::engine::*;

use super::{limit_declared, wrong};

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
        ("sinh(x)*exp(x)", DOWN, "-1/2"),
        ("exp(x)*cosh(x)", DOWN, "1/2"),
        ("cosh(3*x)*exp(-x)", UP, "∞"),
    ]));
}

#[test]
fn hyperbolic_functions_outgrow_a_slower_exponential() {
    wrong(&at(&[
        ("sinh(x)^2*exp(-x)", UP, "∞"),
        ("sinh(x^2)*exp(-x)", UP, "∞"),
        ("sinh(2*x)/exp(x)", UP, "∞"),
        ("tanh(x)", DOWN, "-1"),
    ]));
}

#[test]
fn hyperbolic_functions_cancel_exponentials() {
    wrong(&at(&[
        ("sinh(x) + cosh(x) - exp(x)", UP, "0"),
        ("exp(x) - 2*sinh(x)", UP, "0"),
        ("exp(x) - cosh(2*x)", UP, "-∞"),
        ("cosh(x) - sinh(x)", UP, "0"),
    ]));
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
fn the_gamma_function_compares_by_its_growth() {
    wrong(&at(&[
        ("gamma_function(x)*exp(-x)", UP, "∞"),
        ("gamma_function(x)/exp(2*x)", UP, "∞"),
        ("gamma_function(x)*exp(-x^2)", UP, "0"),
    ]));
}

#[test]
fn airy_and_error_functions_compare_by_their_growth() {
    wrong(&at(&[
        ("airy_bi(x)*exp(-x)", UP, "∞"),
        ("airy_ai(x)*exp(x)", UP, "0"),
        ("imaginary_error_function(x)*exp(-x)", UP, "∞"),
        ("complementary_error_function(x)*exp(x)", UP, "0"),
    ]));
}

#[test]
fn bessel_functions_compare_by_their_growth() {
    wrong(&at(&[
        ("modified_bessel_first_kind(x, 0)*exp(-x)", UP, "0"),
        (
            "modified_bessel_first_kind(x, 0)*exp(-x)*sqrt(x)",
            UP,
            "1/√(2·π)",
        ),
        ("modified_bessel_second_kind(x, 1)*exp(x)", UP, "0"),
        ("modified_bessel_second_kind(x, 1)*exp(2*x)", UP, "∞"),
    ]));
}

#[test]
fn integral_functions_compare_by_their_growth() {
    wrong(&at(&[
        ("exponential_integral(x)*exp(-x)*x", UP, "1"),
        ("exponential_integral(x)*exp(-x)*x", DOWN, "1"),
        ("logarithmic_integral(x)*log(x)/x", UP, "1"),
    ]));
}

#[test]
fn functions_with_powers_and_logarithms_for_growth() {
    wrong(&at(&[
        ("polygamma(x, 1)*exp(-x)", UP, "0"),
        ("polygamma(x, 1)*x", UP, "1"),
        ("lambert_w(x, 0)/log(x)", UP, "1"),
    ]));
}

#[test]
fn a_ratio_with_poles_far_out_is_undecided() {
    for input in [
        "tan(x)*exp(-x)",
        "exp(-x)/sin(x)",
        "exp(-x)/cos(x)",
        "exp(-x)/(1 + sin(x))",
        "exp(-x)*log(1 + sin(x))",
        "exp(x)*bessel_first_kind(x, 0)",
        "gamma_function(-x)*exp(-x)",
    ] {
        let got = limit_declared(&[("x", "Reals")], input, UP, LimitSide::Both);
        assert!(got.starts_with("limit("), "{input}: {got}");
    }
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
