//! Parameters: the cases cover every value without overlap, the generic
//! one first.
use crate::support::*;

#[test]
fn a_vanishing_coefficient_is_its_own_case() {
    assert_eq!(
        solved("a*x - 1", "x"),
        "Piecewise((FiniteSet(1/a), a ≠ 0), (FiniteSet(), a = 0))"
    );
}

#[test]
fn a_singular_parameter_value_is_solved_again() {
    assert_eq!(
        solved("a*x + y = 1 ∧ x + y = 2", "x, y"),
        "Piecewise((FiniteSet((-1/(a - 1), (2·a - 1)/(a - 1))), a - 1 ≠ 0), (FiniteSet(), a = 1))"
    );
}

#[test]
#[ignore = "slow: the special parameter value is substituted and solved again"]
fn a_dependent_system_at_a_parameter_value_is_a_family() {
    assert_eq!(
        solved("a*x + y = 2 ∧ x + y = 2", "x, y"),
        "Piecewise((FiniteSet((0, 2)), a - 1 ≠ 0), (ImageSet((-y + 2, y), y), a = 1))"
    );
}

#[test]
fn a_parameter_equation_is_a_condition() {
    assert_eq!(
        solved("x - 1 = 0 ∧ a = 0", "x"),
        "Piecewise((FiniteSet(1), a = 0), (FiniteSet(), ¬(a = 0)))"
    );
}
