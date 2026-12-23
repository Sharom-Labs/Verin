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

#[test]
fn dependent_transcendental_assignments_respect_the_requested_tuple_order() {
    use crate::engine::*;
    with_ctx(|ctx| {
        declare(
            ctx,
            &[
                ("x", "Reals"),
                ("y", "Reals"),
                ("z", "Reals"),
                ("a", "Reals"),
            ],
        );
        let result = solve_with(
            ctx,
            "z=tanh(x) ∧ y=sinh(cos(a)) ∧ x=cosh(cos(4))",
            "z, x, y",
            "auto",
        )?;
        assert!(
            ctx.is_complete(result, Default::default())?,
            "{}",
            cases_text(ctx, result)
        );
        let expected = [
            parse(ctx, "tanh(cosh(cos(4)))"),
            parse(ctx, "cosh(cos(4))"),
            parse(ctx, "sinh(cos(a))"),
        ];
        assert_eq!(
            ctx.solution_values(result, Default::default())?,
            vec![expected.to_vec()]
        );
        Ok(())
    });
}
