//! Fractions: the numerator is solved, solutions where a denominator
//! vanishes are dropped, and a denominator of parameters alone is where
//! the equation is defined (a guard beside the answer).
use crate::support::*;

#[test]
fn a_root_of_the_denominator_is_not_a_solution() {
    assert_eq!(solved("(x^2 - 1)/(x - 1)", "x"), "FiniteSet(-1)");
}

#[test]
fn cancelling_reciprocals_on_opposite_sides_does_not_admit_their_poles() {
    assert_eq!(
        solved("x^2 - 1/(x^2 - 4) = 4 - 1/(x^2 - 4)", "x"),
        "FiniteSet()"
    );
    assert_eq!(
        solved("x^2 - 1/(x - 1) = 1 - 1/(x - 1)", "x"),
        "FiniteSet(-1)"
    );
}

#[test]
fn a_solution_away_from_the_denominator_is_kept() {
    assert_eq!(solved("x/(x - 1)", "x"), "FiniteSet(0)");
}

#[test]
fn parameter_radicals_keep_their_poles_without_creating_zero_coefficients() {
    use crate::engine::*;
    with_ctx(|ctx| {
        let answer = solve_with(ctx, "(x-y^3)/(y^2*sqrt(1-y^2))", "x", "auto")?;
        assert!(
            ctx.is_complete(answer, Default::default())?,
            "{}",
            cases_text(ctx, answer)
        );
        assert_eq!(
            ctx.solution_values(answer, Default::default())?,
            vec![vec![parse(ctx, "y^3")]]
        );
        let domain = ctx.solution_definedness(answer, Default::default())?;
        for (y, expected) in [
            ("0", Truth::False),
            ("1", Truth::False),
            ("-1", Truth::False),
            ("2", Truth::True),
        ] {
            let test = ctx.substitute(
                domain,
                &[(parse(ctx, "y"), parse(ctx, y))],
                Default::default(),
            )?;
            assert_eq!(
                verin_core_functions::decide(ctx, test)?,
                expected,
                "y={y}: {}",
                text(ctx, test)
            );
        }
        Ok(())
    });
}

#[test]
fn a_parameter_denominator_is_definedness() {
    assert_eq!(solved("(x + 1)/y", "x"), "FiniteSet(-1)  [y ≠ 0]");
}

#[test]
fn a_quadratic_root_away_from_an_algebraic_denominator_is_kept() {
    use crate::engine::*;
    with_ctx(|ctx| {
        let result = solve_with(ctx, "x = 1/(1 + x)", "x", "auto")?;
        let values = ctx.solution_values(result, Default::default())?;
        // These are the two roots of x² + x = 1 by the quadratic formula.
        // Neither can be -1, which is not a root of that polynomial.
        let expected = [
            parse(ctx, "(-1 - sqrt(5))/2"),
            parse(ctx, "(-1 + sqrt(5))/2"),
        ];
        assert_eq!(values.len(), 2);
        let actual = values
            .into_iter()
            .map(|v| ctx.force(ctx.to_root(v[0], Default::default())?))
            .collect::<Result<Vec<_>, _>>()?;
        for root in expected {
            let root = ctx.force(ctx.to_root(root, Default::default())?)?;
            assert!(actual.contains(&root));
        }
        Ok(())
    });
}

#[test]
fn a_pole_moved_into_the_numerator_is_not_a_solution() {
    assert_eq!(solved("1/(1 + 1/(x - 1))", "x"), "FiniteSet()");
}
