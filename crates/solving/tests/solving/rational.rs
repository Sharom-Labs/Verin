//! Fractions: the numerator is solved, solutions where a denominator
//! vanishes are dropped, and a denominator of parameters alone is where
//! the equation is defined (a guard beside the answer).
use crate::support::*;

#[test]
fn a_root_of_the_denominator_is_not_a_solution() {
    assert_eq!(solved("(x^2 - 1)/(x - 1)", "x"), "FiniteSet(-1)");
}

#[test]
fn a_solution_away_from_the_denominator_is_kept() {
    assert_eq!(solved("x/(x - 1)", "x"), "FiniteSet(0)");
}

#[test]
fn a_parameter_denominator_is_definedness() {
    assert_eq!(solved("(x + 1)/y", "x"), "FiniteSet(-1)  [y ≠ 0]");
}
