//! Projection is only necessary: keep principal-branch roots, not every
//! root of the polynomial obtained by eliminating the radicals.
use crate::{engine::SolvingOperations, support::*};

#[test]
fn checks_principal_branches_after_elimination() {
    assert_eq!(solved("sqrt(x) = x - 2", "x"), "FiniteSet(4)");
    assert_eq!(solved("sqrt(x) = -3", "x"), "FiniteSet()");
}

#[test]
fn eliminates_independent_radicals() {
    assert_eq!(solved("sqrt(x) + sqrt(x - 5) = 5", "x"), "FiniteSet(9)");
}

#[test]
fn eliminates_nested_radicals() {
    assert_eq!(solved("sqrt(sqrt(x) + 7) = 3", "x"), "FiniteSet(4)");
}

#[test]
fn retains_an_irrational_root_and_rejects_its_conjugate() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let result = solve_with(ctx, "sqrt(x) = x - 1", "x", "auto")?;

        assert_eq!(
            ctx.solution_values(result, Default::default())?,
            vec![vec![parse(ctx, "3/2 + sqrt(5)/2")]],
        );
        Ok(())
    });
}

#[test]
fn radical_elimination_does_not_reintroduce_a_pole() {
    assert_eq!(solved("(sqrt(x) - x)/(x - 1)", "x"), "FiniteSet(0)");
}

#[test]
fn radical_conjunction_keeps_only_members_that_satisfy_every_equation() {
    assert_eq!(
        solved("sqrt(x) + sqrt(x-5) = 5 ∧ sqrt(x-8) = 1", "x"),
        "FiniteSet(9)"
    );
    assert_eq!(
        solved("sqrt(x) + sqrt(x-5) = 5 ∧ sqrt(x-7) = 1", "x"),
        "FiniteSet()"
    );
}
