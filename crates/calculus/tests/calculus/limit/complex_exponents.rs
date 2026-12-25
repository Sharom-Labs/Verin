//! Exponentials whose exponent is not real: `ω = exp(G)` needs a real `G`.

use crate::engine::*;

use super::{limit_declared, wrong};

const BOTH: LimitSide = LimitSide::Both;

#[test]
fn a_constant_imaginary_part_is_split_off() {
    wrong(&[
        ("exp(x + 4*I)", "infinity", BOTH, "complex_infinity"),
        ("exp(4*I - x)", "infinity", BOTH, "0"),
        ("exp(x + 4*I)*exp(-x)", "infinity", BOTH, "exp(4·ⅈ)"),
    ]);
}

/// `4 > π`: the principal logarithm of `exp(4ⅈ)` is `4ⅈ - 2πⅈ`, so the
/// answer may not be `4ⅈ`.
#[test]
fn a_logarithm_keeps_the_principal_branch() {
    wrong(&[
        ("log(exp(4*I - x)) + x", "infinity", BOTH, "log(exp(4·ⅈ))"),
        (
            "log(exp(4*I - x) + exp(-2*x)) + x",
            "infinity",
            BOTH,
            "log(exp(4·ⅈ))",
        ),
    ]);
}

#[test]
fn an_exponent_that_leaves_the_real_line_is_undecided() {
    for input in ["exp(x + I*log(x))", "log(exp(I*log(x) - x)) + x"] {
        let got = limit_declared(&[("x", "Reals")], input, "infinity", BOTH);
        assert!(got.starts_with("limit("), "{input}: {got}");
    }
}

/// `complex_infinity` from one side may agree with `∞` from the other: for
/// `z = 0` this is `2·cosh(1/x)`.
#[test]
fn an_unknown_direction_does_not_disprove_a_limit() {
    let symbols = [("x", "Reals"), ("z", "Complexes")];
    let got = limit_declared(&symbols, "exp(z + 1/x) + exp(-1/x)", "0", BOTH);
    assert!(got.starts_with("limit("), "{got}");
}

#[test]
fn a_direction_off_the_real_line_disproves_a_limit() {
    let got = limit_declared(&[("x", "Reals")], "exp(4*I + 1/x) + exp(-1/x)", "0", BOTH);
    assert!(got.starts_with("no_limit("), "{got}");
}

/// The exponent is real because `1/x` stays inside `(-1, 1)`.
#[test]
fn exponents_with_inverse_functions_are_real_on_a_tail() {
    wrong(&[
        ("exp(x^2*arcsin(1/x))", "infinity", BOTH, "∞"),
        ("exp(-x*arccos(1/x))", "infinity", BOTH, "0"),
    ]);
}
