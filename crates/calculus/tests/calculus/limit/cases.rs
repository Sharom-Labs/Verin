//! Answers that depend on a real parameter's sign: a complete case split.

use crate::engine::*;

use super::limit_declared;

#[test]
fn exponential_with_a_real_rate() {
    assert_eq!(
        limit_declared(&[("a", "Reals")], "exp(a*x)", "infinity", LimitSide::Both),
        "Piecewise((∞, a > 0), (1, a = 0), otherwise=0)"
    );
}

#[test]
fn power_with_a_real_exponent_from_the_right() {
    assert_eq!(
        limit_declared(&[("a", "Reals")], "x**a", "0", LimitSide::Right),
        "Piecewise((0, a > 0), (1, a = 0), otherwise=∞)"
    );
}

#[test]
fn a_pole_with_a_real_residue() {
    assert_eq!(
        limit_declared(&[("a", "Reals")], "a/x", "0", LimitSide::Right),
        "Piecewise((∞, a > 0), (0, a = 0), otherwise=-∞)"
    );
}

#[test]
fn a_complex_parameter_is_not_split() {
    assert_eq!(
        limit_declared(&[], "exp(a*x)", "infinity", LimitSide::Both),
        "limit(exp(a·x), x, ∞)"
    );
}
