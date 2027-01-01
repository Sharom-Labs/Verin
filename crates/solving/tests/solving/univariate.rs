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
fn a_scalar_positive_power_keeps_its_complex_zero() {
    use verin_api::{RewritingOperations, SolvingOperations};
    with_ctx(|ctx| {
        let answer = solve_with(ctx, "(1-x-I)^4 = 0", "x", "auto")?;
        assert!(
            ctx.is_complete(answer, Default::default())?,
            "{}",
            cases_text(ctx, answer)
        );
        assert_eq!(
            ctx.solution_values(answer, Default::default())?,
            vec![vec![parse(ctx, "1-I")]]
        );
        Ok(())
    });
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

fn binomial_at(rows: &[(&str, &str)]) {
    use crate::engine::*;
    with_ctx(|ctx| {
        let answer = solve_with(ctx, "2*x^3 = a", "x", "auto")?;
        assert!(
            ctx.is_complete(answer, Default::default())?,
            "{}",
            cases_text(ctx, answer)
        );
        for &(parameter, expected) in rows {
            let replacement = [(parse(ctx, "a"), parse(ctx, parameter))];
            let specialized =
                ctx.force(ctx.substitute(answer, &replacement, Default::default())?)?;
            let values = ctx.solution_values(specialized, Default::default())?;
            let mut distinct = Vec::new();
            for value in &values {
                assert_eq!(value.len(), 1);
                let root = ctx.force(ctx.to_root(value[0], Default::default())?)?;
                assert!(!distinct.contains(&root), "{parameter}: repeated root");
                distinct.push(root);
                let cube = ctx.power(root, parse(ctx, "3"))?;
                let exact = ctx.force(ctx.to_root(cube, Default::default())?)?;
                assert_eq!(
                    exact,
                    parse(ctx, expected),
                    "{parameter}: {}",
                    text(ctx, root)
                );
            }
            assert_eq!(values.len(), if parameter == "0" { 1 } else { 3 });
        }
        Ok(())
    });
}

#[test]
fn a_parameterized_complex_binomial_has_one_root_at_zero() {
    binomial_at(&[("0", "0")]);
}

#[test]
fn a_parameterized_complex_binomial_has_every_root_after_specialization() {
    binomial_at(&[("16", "8")]);
}

#[test]
fn a_parameterized_complex_binomial_has_every_root_of_a_negative_value() {
    binomial_at(&[("-16", "-8")]);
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

fn quadratic_square_at(rows: &[(&str, &[&str])]) {
    use crate::engine::*;
    with_ctx(|ctx| {
        let answer = solve_with(ctx, "(x^2-1)^2 = a", "x", "auto")?;
        assert!(
            ctx.is_complete(answer, Default::default())?,
            "{}",
            cases_text(ctx, answer)
        );
        let parameter = parse(ctx, "a");
        for &(at, expected) in rows {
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

#[test]
fn a_parameterized_quadratic_square_keeps_its_double_roots() {
    quadratic_square_at(&[("0", &["-1", "1"][..])]);
}

#[test]
fn a_parameterized_quadratic_square_keeps_the_root_zero() {
    quadratic_square_at(&[("1", &["0", "sqrt(2)", "-sqrt(2)"][..])]);
}

#[test]
fn a_parameterized_quadratic_square_keeps_all_specialized_roots() {
    quadratic_square_at(&[("4", &["sqrt(3)", "-sqrt(3)", "I", "-I"][..])]);
}

#[test]
fn a_sparse_polynomial_costs_its_terms_not_its_degree() {
    let got = solved("x^1000000000 + a*x + 1", "x");
    assert!(got.starts_with("solve("), "{got}");
}

#[test]
fn a_total_degree_past_the_machine_word_is_not_a_small_one() {
    // 2³¹ + 2³¹ wraps to zero in 32 bits.
    let got = solved("x^2147483648*y^2147483648 = 1", "x, y");
    assert!(got.starts_with("solve("), "{got}");
}
