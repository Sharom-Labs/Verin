//! One polynomial in one unknown.
use crate::support::*;

#[test]
fn rational_roots_in_root_order() {
    assert_eq!(solved("x^2 - 4", "x"), "FiniteSet(-2, 2)");
}

#[test]
fn a_repeated_root_is_listed_once() {
    assert_eq!(solved("(x - 1)^2*(x + 2)", "x"), "FiniteSet(-2, 1)");
}

#[test]
fn higher_degrees_give_root_values() {
    assert_eq!(
        solved("x^3 - x - 1", "x"),
        "FiniteSet(root((t ↦ -t + t³ - 1), 0), root((t ↦ -t + t³ - 1), 1), root((t ↦ -t + t³ - 1), 2))"
    );
}

#[test]
fn binomials_give_radicals() {
    assert_eq!(
        solved("x^3 - 2", "x"),
        "FiniteSet(∛2, -∛(-1)·∛2, (-1)^(2/3)·∛2)"
    );
}

#[test]
fn the_quadratic_formula_splits_on_the_discriminant() {
    assert_eq!(
        solved("a*x^2 + b*x + c", "x"),
        "Piecewise((FiniteSet(-b/(2·a)), a ≠ 0 ∧ -4·a·c + b² = 0), (FiniteSet((-b - √(-4·a·c + b²))/(2·a), (-b + √(-4·a·c + b²))/(2·a)), a ≠ 0 ∧ -4·a·c + b² ≠ 0), (FiniteSet(-c/b), a = 0 ∧ b ≠ 0), (ImageSet(x, x), b = 0 ∧ a = 0 ∧ c = 0), (FiniteSet(), b = 0 ∧ a = 0 ∧ c ≠ 0))"
    );
}

#[test]
fn a_nonzero_constant_has_no_solution() {
    assert_eq!(solved("x - x + 3", "x"), "FiniteSet()");
}

#[test]
fn several_equations_keep_common_roots() {
    assert_eq!(solved("x^2 - 1 = 0 ∧ x^2 + x = 0", "x"), "FiniteSet(-1)");
}

#[test]
fn a_cubic_over_parameters_is_unsolved() {
    assert_eq!(
        solved("x^3 + a*x + 1", "x"),
        "solve((x³ + a·x + 1 = 0,), (x,))"
    );
}

#[test]
fn a_closed_real_discriminant_can_be_separated_from_zero() {
    use verin_api::{RewritingOperations, SolvingOperations};

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (equation, count) in [("x^2 = 1 - arcosh(2)", 0), ("x^2 = arcosh(2) - 1", 2)] {
            let answer = solve_with(ctx, equation, "x", "auto")?;
            assert!(ctx.is_complete(answer, Default::default())?, "{equation}");
            assert_eq!(
                ctx.solution_values(answer, Default::default())?.len(),
                count,
                "{equation}"
            );
        }
        Ok(())
    });
}

#[test]
fn a_parameterized_quadratic_square_keeps_all_specialized_roots() {
    use crate::engine::*;
    with_ctx(|ctx| {
        let answer = solve_with(ctx, "(x^2-1)^2 = a", "x", "auto")?;
        assert!(
            ctx.is_complete(answer, Default::default())?,
            "{}",
            cases_text(ctx, answer)
        );
        let parameter = parse(ctx, "a");
        for (at, expected) in [
            ("0", &["-1", "1"][..]),
            ("1", &["0", "sqrt(2)", "-sqrt(2)"][..]),
            ("4", &["sqrt(3)", "-sqrt(3)", "I", "-I"][..]),
        ] {
            let specialized = ctx.force(ctx.substitute(
                answer,
                &[(parameter, parse(ctx, at))],
                Default::default(),
            )?)?;
            let actual = ctx.solution_values(specialized, Default::default())?;
            assert_eq!(actual.len(), expected.len(), "{at}");
            let exact = |expr| ctx.force(ctx.to_root(expr, Default::default())?);
            let actual = actual
                .iter()
                .map(|v| exact(v[0]))
                .collect::<Result<Vec<_>, _>>()?;
            for root in expected {
                let root = exact(parse(ctx, root))?;
                assert!(actual.contains(&root), "{at}: missing {}", text(ctx, root));
            }
        }
        Ok(())
    });
}
