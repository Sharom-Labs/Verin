//! The unknowns' domains: a real unknown gets only real solutions.
use crate::support::*;

#[test]
fn a_real_unknown_gets_real_roots() {
    assert_eq!(
        solved_declared(&[("x", "Reals")], "x^3 - x - 1", "x"),
        "FiniteSet(root((t ↦ -t + t³ - 1), 0))"
    );
    assert_eq!(
        solved_declared(&[("x", "Reals")], "x^2 + 1", "x"),
        "FiniteSet()"
    );
}

#[test]
fn a_real_quadratic_splits_on_the_sign_of_the_discriminant() {
    assert_eq!(
        solved_declared(&[("x", "Reals"), ("r", "Reals")], "x^2 + r", "x"),
        "Piecewise((FiniteSet(-√(-4·r)/2, √(-4·r)/2), -4·r > 0), (FiniteSet(0), -4·r = 0), (FiniteSet(), -4·r < 0))"
    );
}

#[test]
fn another_domain_keeps_its_members() {
    assert_eq!(
        solved_declared(&[("x", "PositiveReals")], "x^2 - 4", "x"),
        "FiniteSet(2)"
    );
    assert_eq!(
        solved_declared(&[("x", "Integers")], "2*x^2 - 3*x + 1", "x"),
        "FiniteSet(1)"
    );
}

#[test]
fn an_empty_membership_constraint_excludes_an_exact_root() {
    assert_eq!(
        solved_declared(&[("x", "Reals")], "x = 2 ∧ x ∈ FiniteSet()", "x"),
        "FiniteSet()"
    );
}

#[test]
fn a_real_linear_system_with_complex_coefficients_asks_for_membership() {
    assert_eq!(
        solved_declared(&[("x", "Reals")], "a*x - 1", "x"),
        "Piecewise((FiniteSet(1/a), a ≠ 0 ∧ 1/a ∈ ℝ), (FiniteSet(), a ≠ 0 ∧ ¬(1/a ∈ ℝ) ∨ a = 0))"
    );
}
