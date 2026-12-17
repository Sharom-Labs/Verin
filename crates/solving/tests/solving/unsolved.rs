//! A region no method handles holds the unevaluated `solve(...)`; nothing
//! raises, and the solution is not complete.
use crate::support::*;

#[test]
fn a_transcendental_equation_is_unsolved() {
    assert_eq!(solved("x - cos(x)", "x"), "solve((x - cos(x) = 0,), (x,))");
    assert!(!complete("x - cos(x)", "x"));
}

#[test]
#[ignore = "slow: factoring, then every factor solved and checked for definedness"]
fn known_solutions_join_the_unsolved_rest() {
    assert_eq!(
        solved("x*cos(x) - x^2", "x"),
        "Union(FiniteSet(0), solve((x - cos(x) = 0,), (x,)))"
    );
    assert!(!complete("x*cos(x) - x^2", "x"));
}

#[test]
fn a_solved_answer_is_complete() {
    assert!(complete("x^2 - 4", "x"));
    assert!(complete("a*x - 1", "x"));
}

#[test]
fn invalid_input_still_raises() {
    with_ctx(|ctx| {
        assert!(solve_with(ctx, "x > 1", "x", "auto").is_err());
        assert!(solve_with(ctx, "x + y", "", "auto").is_err());
        assert!(solve_with(ctx, "x + 1", "x + 1", "auto").is_err());
        Ok(())
    });
}

#[test]
fn one_symbol_needs_no_unknowns() {
    with_ctx(|ctx| {
        let result = solve_with(ctx, "x^2 - 9", "", "auto")?;
        assert_eq!(cases_text(ctx, result), "FiniteSet(-3, 3)");
        Ok(())
    });
}
