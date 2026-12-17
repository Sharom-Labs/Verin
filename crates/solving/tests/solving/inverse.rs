//! One function of the unknown, inverted with every branch.
use crate::support::*;

#[test]
fn sine_zero_is_a_family_over_the_integers() {
    assert_eq!(solved("sin(x)", "x"), "ImageSet(_0·π, _0)");
}

#[test]
fn a_complex_exponential_has_every_logarithm() {
    assert_eq!(
        solved("exp(x) - a", "x"),
        "Piecewise((ImageSet(2·_0·π·ⅈ + log(a), _0), a ≠ 0), (FiniteSet(), a = 0))"
    );
}

#[test]
fn a_real_exponential_needs_a_positive_value() {
    assert_eq!(
        solved_declared(&[("x", "Reals")], "exp(x) - a", "x"),
        "Piecewise((FiniteSet(log(a)), a > 0), (FiniteSet(), ¬(a > 0)))"
    );
}

#[test]
fn a_polynomial_in_the_function_is_solved_first() {
    assert_eq!(
        solved_declared(&[("x", "Reals")], "exp(2*x) - 3*exp(x) + 2", "x"),
        "FiniteSet(0, log(2))"
    );
}

#[test]
fn the_argument_is_solved_after_inverting() {
    assert_eq!(
        solved_declared(&[("x", "Reals")], "log(2*x + 1) - 3", "x"),
        "FiniteSet((exp(3) - 1)/2)"
    );
}

#[test]
fn cosine_of_a_general_value_has_two_families() {
    assert_eq!(
        solved("cos(x) - a", "x"),
        "Union(ImageSet(2·_0·π + arccos(a), _0), ImageSet(2·_0·π - arccos(a), _0))"
    );
}
