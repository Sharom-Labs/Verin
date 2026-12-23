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
fn a_parameter_denominator_is_definedness() {
    assert_eq!(solved("(x + 1)/y", "x"), "FiniteSet(-1)  [y ≠ 0]");
}

#[test]
fn cotangent_double_angle_equations_exclude_the_common_poles() {
    use crate::engine::*;
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let answer = solve_with(ctx, "cot(x) = 2*cot(2*x)", "x", "auto")?;
        assert!(
            ctx.is_complete(answer, Default::default())?,
            "{}",
            cases_text(ctx, answer)
        );
        assert!(ctx.solution_values(answer, Default::default())?.is_empty());

        let answer = solve_with(ctx, "cot(x) = -cot(2*x) ∧ 0 <= x ∧ x < pi", "x", "auto")?;
        assert!(
            ctx.is_complete(answer, Default::default())?,
            "{}",
            cases_text(ctx, answer)
        );
        let values = ctx.solution_values(answer, Default::default())?;
        assert_eq!(values.len(), 2);
        for root in ["pi/3", "2*pi/3"] {
            assert!(
                values.contains(&vec![parse(ctx, root)]),
                "missing {root}: {}",
                cases_text(ctx, answer)
            );
        }
        Ok(())
    });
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

#[test]
fn tangent_products_omit_the_periodic_poles_but_keep_every_other_root() {
    use crate::engine::*;
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (equation, roots) in [
            (
                "tan(2*x)*tan(7*x) = 1",
                &[
                    "pi/18", "pi/6", "5*pi/18", "7*pi/18", "11*pi/18", "13*pi/18", "5*pi/6",
                    "17*pi/18",
                ][..],
            ),
            (
                "tan(x)*tan(3*x) = 1",
                &["pi/8", "3*pi/8", "5*pi/8", "7*pi/8"][..],
            ),
        ] {
            let input = format!("{equation} ∧ 0 <= x ∧ x < pi");
            let answer = solve_with(ctx, &input, "x", "auto")?;
            assert!(
                ctx.is_complete(answer, Default::default())?,
                "{input}: {}",
                cases_text(ctx, answer)
            );
            let values = ctx.solution_values(answer, Default::default())?;
            assert_eq!(values.len(), roots.len(), "{input}");
            for root in roots {
                assert!(
                    values.contains(&vec![parse(ctx, root)]),
                    "{input}: missing {root}"
                );
            }
        }
        Ok(())
    });
}
