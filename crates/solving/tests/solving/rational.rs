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
}

#[test]
fn cancelling_reciprocals_on_opposite_sides_keeps_the_other_root() {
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
fn symbolic_affine_fractions_preserve_poles_in_finite_and_degenerate_cases() {
    use crate::engine::*;
    with_ctx(|ctx| {
        let answer = solve_with(ctx, "y = b/(1+a*x)", "x", "auto")?;
        assert!(
            ctx.is_complete(answer, Default::default())?,
            "{}",
            cases_text(ctx, answer)
        );
        let set = ctx.solution_set(answer, Default::default())?;
        for (a, b, y, expected) in [
            ("2", "6", "1", "FiniteSet(5/2)"),
            ("2", "0", "1", "FiniteSet()"),
            ("2", "0", "0", "ImageSet(x, x, where=1+2*x != 0)"),
        ] {
            let replacement = [
                (parse(ctx, "a"), parse(ctx, a)),
                (parse(ctx, "b"), parse(ctx, b)),
                (parse(ctx, "y"), parse(ctx, y)),
            ];
            let actual = ctx.force(ctx.substitute(set, &replacement, Default::default())?)?;
            assert_eq!(
                actual,
                parse(ctx, expected),
                "{a}, {b}, {y}: {}",
                text(ctx, actual)
            );
        }
        // A constant nonzero denominator may leave a vacuous restriction
        // after specializing the symbolic family.
        let actual = ctx.force(ctx.substitute(
            set,
            &[
                (parse(ctx, "a"), parse(ctx, "0")),
                (parse(ctx, "b"), parse(ctx, "4")),
                (parse(ctx, "y"), parse(ctx, "4")),
            ],
            Default::default(),
        )?)?;
        let unrestricted = parse(ctx, "ImageSet(x, x)");
        if actual != unrestricted {
            let NodeView::Call {
                function,
                arguments: [element, parameter, restriction],
            } = ctx.view(actual)?
            else {
                panic!(
                    "expected an everywhere-defined identity family: {}",
                    text(ctx, actual)
                );
            };
            let NodeView::Call {
                function: expected,
                arguments,
            } = ctx.view(unrestricted)?
            else {
                unreachable!();
            };
            assert_eq!(function, expected);
            assert_eq!(&[*element, *parameter], arguments);
            assert_eq!(
                verin_core_functions::decide(ctx, *restriction)?,
                Truth::True
            );
        }
        Ok(())
    });
}

#[test]
fn a_pole_moved_into_the_numerator_is_not_a_solution() {
    assert_eq!(solved("1/(1 + 1/(x - 1))", "x"), "FiniteSet()");
}

fn has_roots_below_pi(equation: &str, roots: &[&str]) {
    use crate::engine::*;
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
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
        Ok(())
    });
}

#[test]
fn tangent_products_omit_the_periodic_poles() {
    has_roots_below_pi(
        "tan(x)*tan(3*x) = 1",
        &["pi/8", "3*pi/8", "5*pi/8", "7*pi/8"],
    );
}

#[test]
fn tangent_products_keep_every_other_root() {
    has_roots_below_pi(
        "tan(2*x)*tan(3*x) = 1",
        &["pi/10", "3*pi/10", "7*pi/10", "9*pi/10"],
    );
}

#[test]
#[ignore = "slow: compares eight roots with the window"]
fn tangent_products_keep_eight_other_roots() {
    has_roots_below_pi(
        "tan(2*x)*tan(7*x) = 1",
        &[
            "pi/18", "pi/6", "5*pi/18", "7*pi/18", "11*pi/18", "13*pi/18", "5*pi/6", "17*pi/18",
        ],
    );
}

#[test]
fn a_numerator_without_unknowns_still_constrains_independent_blocks() {
    // 1/(x·y) is never zero, whatever the other two equations say.
    assert_eq!(
        solved("1/(x*y) = 0 ∧ x^2 = 1 ∧ y^2 = 1", "x, y"),
        "FiniteSet()"
    );
}
