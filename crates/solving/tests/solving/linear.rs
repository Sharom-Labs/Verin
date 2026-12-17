//! Linear systems: unique solutions, families over free unknowns, and no
//! solution.
use crate::support::*;

#[test]
fn a_square_system_has_one_solution() {
    assert_eq!(solved("x + y = 3 ∧ x - y = 1", "x, y"), "FiniteSet((2, 1))");
}

#[test]
fn an_underdetermined_system_is_a_family_over_free_unknowns() {
    assert_eq!(solved("x + y - 1", "x, y"), "ImageSet((-y + 1, y), y)");
}

#[test]
fn numeric_pivots_are_preferred_so_no_case_is_needed() {
    // The approved example: `a` stays free, `b` is solved.
    assert_eq!(
        solved("a*x + b - 3*x - 5", "a, b"),
        "ImageSet((a, -a·x + 3·x + 5), a)"
    );
}

#[test]
fn inconsistent_equations_have_no_solution() {
    assert_eq!(solved("x + y = 1 ∧ x + y = 2", "x, y"), "FiniteSet()");
}

#[test]
fn an_unknown_absent_from_every_equation_is_free() {
    assert_eq!(solved("x - 2", "x, y"), "ImageSet((2, y), y)");
}
