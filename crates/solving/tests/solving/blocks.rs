//! Equations that share no unknowns are solved apart and combined.
use crate::support::*;

#[test]
fn independent_systems_combine_into_tuples() {
    assert_eq!(
        solved("x^2 - 1 = 0 ∧ y^2 - 4 = 0", "x, y"),
        "FiniteSet((-1, -2), (-1, 2), (1, -2), (1, 2))"
    );
}

#[test]
fn a_block_without_solutions_leaves_none() {
    assert_eq!(
        solved("x^2 - 1 = 0 ∧ y*0 + 3 = 0 ∧ y^2 = 4", "x, y"),
        "FiniteSet()"
    );
}

#[test]
fn parameter_cases_of_a_block_carry_over() {
    assert_eq!(
        solved("x^2 - 1 = 0 ∧ a*y - 1 = 0", "x, y"),
        "Piecewise((FiniteSet((-1, 1/a), (1, 1/a)), a ≠ 0), (FiniteSet(), a = 0))"
    );
}
