//! Polynomial systems through lexicographic Gröbner bases.
use crate::support::*;

#[test]
fn a_triangular_system_with_rational_roots() {
    assert_eq!(
        solved("a^2 - 1 = 0 ∧ b - a - 2 = 0", "a, b"),
        "FiniteSet((-1, 1), (1, 3))"
    );
}

#[test]
#[ignore = "slow: a lexicographic basis, then four root values substituted into the shape"]
fn a_system_in_shape_position_gives_root_values() {
    assert_eq!(
        solved("x^2 + y^2 - 4 = 0 ∧ x*y - 1 = 0", "x, y"),
        "FiniteSet((root((#1 ↦ -4·#1² + #1⁴ + 1), 1), root((#1 ↦ -4·#1² + #1⁴ + 1), 0)), (root((#1 ↦ -4·#1² + #1⁴ + 1), 0), root((#1 ↦ -4·#1² + #1⁴ + 1), 1)), (root((#1 ↦ -4·#1² + #1⁴ + 1), 3), root((#1 ↦ -4·#1² + #1⁴ + 1), 2)), (root((#1 ↦ -4·#1² + #1⁴ + 1), 2), root((#1 ↦ -4·#1² + #1⁴ + 1), 3)))"
    );
}

#[test]
fn an_inconsistent_system_has_no_solution() {
    assert_eq!(solved("x*y - 1 = 0 ∧ x = 0", "x, y"), "FiniteSet()");
}

#[test]
fn a_positive_dimensional_system_is_unsolved() {
    assert_eq!(
        solved("x^2 - y^2 = 0 ∧ x^3 - x*y^2 = 0", "x, y"),
        "solve((-y² + x² = 0, -x·y² + x³ = 0), (x, y))"
    );
}

#[test]
#[ignore = "slow: a lexicographic basis, then each root solved again"]
fn rational_roots_are_solved_again_below() {
    let answer = with_ctx(|ctx| {
        let result = solve_with(ctx, "x^2 - y = 0 ∧ y^2 - 1 = 0", "x, y", "groebner")?;
        Ok(cases_text(ctx, result))
    });
    assert_eq!(answer, "FiniteSet((-ⅈ, -1), (ⅈ, -1), (-1, 1), (1, 1))");
}

#[test]
#[ignore = "slow: each root of the eliminated equation solved again"]
fn elimination_by_substitution_finds_the_same_solutions() {
    assert_eq!(
        solved("x^2 - y = 0 ∧ y^2 - 1 = 0", "x, y"),
        "FiniteSet((-1, 1), (1, 1), (-ⅈ, -1), (ⅈ, -1))"
    );
}

#[test]
#[ignore = "slow: two independent exact eliminations with irrational lifts"]
fn resultant_lifts_irrational_coordinates_without_a_pole() {
    let input = "x^2 + y^2 = 4 ∧ x*y = 1";
    with_ctx(|ctx| {
        let expected = solve_with(ctx, input, "x, y", "groebner")?;
        assert_eq!(solve_with(ctx, input, "x, y", "resultant")?, expected);
        Ok(())
    });
}
