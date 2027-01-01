//! Answers that depend on parameters are complete case splits.
use crate::support::*;

#[test]
#[ignore = "slow: case splits factor conditions and integrate each special case again"]
fn special_cases_come_first() {
    assert_eq!(
        integral("1/(x**2 + a)"),
        "Piecewise((-1/x, a = 0), otherwise=(-log(x - 2·a·√(-1/(4·a)))·√(-1/(4·a)) + log(x + 2·a·√(-1/(4·a)))·√(-1/(4·a))  (¬(x - 2·a·√(-1/(4·a)) ∈ NonpositiveReals), ¬(x + 2·a·√(-1/(4·a)) ∈ NonpositiveReals))))  (x² + a ≠ 0)"
    );
    assert_eq!(
        integral("1/(a*x + 1)"),
        "Piecewise((x, a = 0), otherwise=(log(x + 1/a)/a  (¬(x + 1/a ∈ NonpositiveReals))))  (a·x + 1 ≠ 0)"
    );
}

#[test]
#[ignore = "slow: case splits factor conditions and integrate each special case again"]
fn real_parameters_split_by_sign() {
    assert_eq!(
        integral_declared(&[("x", "Reals"), ("a", "Reals")], "1/(x**2 + a)", "x"),
        "Piecewise((-1/x, a = 0), (-log(|-x + 2·a·√(-1/(4·a))|)·√(-1/(4·a)) + log(|x + 2·a·√(-1/(4·a))|)·√(-1/(4·a)), -1/(4·a) > 0), otherwise=(2·arctan(x/(2·a·√(1/(4·a))))·√(1/(4·a))  (a ≠ 0)))  (x² + a ≠ 0)"
    );
}

#[test]
#[ignore = "slow: case splits factor conditions and integrate each special case again"]
fn several_parameters() {
    assert_eq!(
        integral("1/(a + b*x**2)"),
        "Piecewise((x/a, b = 0), (-1/(b·x), a = 0), otherwise=(-log(x - 2·a·√(-1/(4·a·b)))·√(-1/(4·a·b)) + log(x + 2·a·√(-1/(4·a·b)))·√(-1/(4·a·b))  (¬(x - 2·a·√(-1/(4·a·b)) ∈ NonpositiveReals), ¬(x + 2·a·√(-1/(4·a·b)) ∈ NonpositiveReals))))  (b·x² + a ≠ 0)"
    );
}

#[test]
#[ignore = "slow: case splits factor conditions and integrate each special case again"]
fn unsolvable_cases_stay_unevaluated() {
    // a² + 1 = 0 has no parameter to solve for linearly: its branch is the
    // unevaluated integral.
    let result = integral("1/((a**2 + 1)*x**2 + 1)");
    assert_eq!(
        result,
        "Piecewise(((-log(x - 2·√(-1/(4·a² + 4)))·√(-1/(4·a² + 4)) + log(x + 2·√(-1/(4·a² + 4)))·√(-1/(4·a² + 4))  (¬(x - 2·√(-1/(4·a² + 4)) ∈ NonpositiveReals), ¬(x + 2·√(-1/(4·a² + 4)) ∈ NonpositiveReals))), a² + 1 ≠ 0), otherwise=integral(1/((a² + 1)·x² + 1), x))  ((a² + 1)·x² + 1 ≠ 0)"
    );
}

#[test]
#[ignore = "slow: specialize a definite result at a resonant rate"]
fn definite_exp_product_keeps_the_equal_rate_case() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(
            ctx,
            &[
                ("x", "PositiveReals"),
                ("a", "PositiveReals"),
                ("b", "PositiveReals"),
                ("h", "PositiveReals"),
            ],
        );
        let x = parse(ctx, "x");
        let input = parse(ctx, "a*exp(a*x)*exp(-b*x)");
        let result = ctx.force(ctx.integrate(
            input,
            x,
            IntegrateOptions {
                over: Some(Value::Expr(parse(ctx, "(0,h)"))),
                ..Default::default()
            },
        )?)?;
        assert!(ctx.is_complete(result, IsCompleteOptions::default())?);
        let at_equal =
            verin_rewriting::substitute(ctx, result, &[(parse(ctx, "b"), parse(ctx, "a"))])?;
        assert_eq!(at_equal, parse(ctx, "a*h"));
        Ok(())
    });
}

/// The solved terms cancel `1/y`, so they don't show where it is defined;
/// the integral that is left doesn't either.
#[test]
fn a_partly_solved_integral_keeps_the_domain_of_its_parameters() {
    assert_eq!(
        integral("(x + (1/y + 1)^2 - 1/y^2 - 2/y)*exp(x) + gamma_function(x)"),
        "-exp(x) + (x + 1)·exp(x) + integral(gamma_function(x), x)  (y ≠ 0)"
    );
}

#[test]
fn an_integral_that_is_left_shows_its_own_integrand() {
    assert_eq!(
        integral("log(y)*gamma_function(x) + x"),
        "x²/2 + integral(log(y)·gamma_function(x), x)"
    );
}

#[test]
#[ignore = "slow: cancels logarithms of a parameter"]
fn partly_solved_integrals_keep_the_domain_of_a_logarithm() {
    with_ctx(|ctx| {
        let one = "((log(y) + 1)^2 - log(y)^2 - 2*log(y))";
        for solved in [
            format!("(x + {one})^2*exp(x)"),
            format!("(x + {one})*sin(x)"),
        ] {
            let input = parse(ctx, &format!("{solved} + x^x"));
            let result = text(ctx, integrate_with(ctx, input, "x", "auto")?);
            assert!(result.contains("integral(x^x, x)"), "{result}");
            assert!(result.ends_with("(y ≠ 0)"), "{result}");
        }
        let left = parse(ctx, "log(y)*x^x + x");
        let result = text(ctx, integrate_with(ctx, left, "x", "auto")?);
        assert_eq!(result, "x²/2 + integral(log(y)·x^x, x)");
        Ok(())
    });
}
