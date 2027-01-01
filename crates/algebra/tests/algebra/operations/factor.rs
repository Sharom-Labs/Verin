use crate::support::*;

#[test]
fn univariate_polynomials_factor_into_irreducibles() {
    assert_eq!(after("x**2-1", factor), "(x - 1)·(x + 1)");
    assert_eq!(after("x**4-1", factor), "(x - 1)·(x + 1)·(x² + 1)");
    assert_eq!(after("x**3-3*x**2+3*x-1", factor), "(x - 1)³");
}

#[test]
fn the_rational_constant_comes_out_front() {
    assert_eq!(after("2*x**2-2", factor), "2·(x - 1)·(x + 1)");
    assert_eq!(after("x**2/2-1/2", factor), "(x - 1)·(x + 1)/2");
    assert_eq!(after("-x**2+1", factor), "-(x - 1)·(x + 1)");
}

#[test]
fn rational_functions_factor_and_cancel_with_a_guard() {
    assert_eq!(after("(x**2-1)/(x+1)", factor), "x - 1  (x + 1 ≠ 0)");
}

#[test]
fn multivariate_polynomials_split_by_content_and_square_free_parts() {
    assert_eq!(after("x**2*y - y", factor), "y·(x - 1)·(x + 1)");
    assert_eq!(after("x**2+2*x*y+y**2", factor), "(x + y)²");
}

#[test]
fn multivariate_polynomials_factor_into_irreducibles() {
    assert_eq!(after("x**2-y**2", factor), "(x + y)·(x - y)");
}

#[test]
fn products_combine_multiplicities_and_preserve_signed_content() {
    with_ctx(|ctx| {
        let input = parse(ctx, "(2-2*x^2)*(x^2+2*x+1)*(x^2-y^2)");
        let expected = parse(ctx, "-2*(x-1)*(x+1)^3*(x-y)*(x+y)");
        assert_eq!(factor(ctx, input)?, expected);
        assert_eq!(expand(ctx, expected)?, expand(ctx, input)?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: three bivariate factors"]
fn several_multivariate_factors() {
    assert_eq!(
        after("x**3*y - x*y**3 + x**2 - y**2", factor),
        "(x·y + 1)·(x + y)·(x - y)"
    );
}

#[test]
fn generators_factor_like_variables() {
    assert_eq!(after("sin(x)**2-1", factor), "(sin(x) - 1)·(sin(x) + 1)");
}

#[test]
fn constants_stay_numbers() {
    assert_eq!(after("6", factor), "6");
    assert_eq!(after("0", factor), "0");
}

#[test]
#[ignore = "slow: factor a large expanded numerator with a domain guard"]
fn expanded_geometric_sum_preserves_cancelled_denominator_guard() {
    let sum = (1..37).fold(String::from("1"), |sum, n| format!("{sum}+x**{n}"));
    let expanded = format!("({sum})*(x**2-1)/(x+1)");
    // The geometric sum times x - 1 is x^37 - 1. The input still
    // excludes x = -1 through its original denominator.
    let expected = after("(x**37-1)*(x+1)/(x+1)", factor);
    assert_eq!(after(&expanded, factor), expected);
    assert!(expected.contains("x + 1 ≠ 0"));
}

#[test]
fn factoring_a_zero_polynomial_in_logarithms_keeps_their_domain() {
    use verin_kernel::{ErrorKind, NodeView};
    with_checked_ctx(|ctx| {
        let x = parse(ctx, "x");
        let input = parse(ctx, "(1+log(x))*x-x-x*log(x)");
        let value = ctx.force(factor(ctx, input)?)?;
        let NodeView::Guarded { value: body, .. } = ctx.view(value)? else {
            panic!(
                "factoring lost the logarithm's domain: {}",
                text(ctx, value)
            );
        };
        assert_eq!(body, parse(ctx, "0"));
        let at = |point| verin_rewriting::substitute(ctx, value, &[(x, parse(ctx, point))]);
        assert_eq!(at("2")?, parse(ctx, "0"));
        assert!(matches!(
            at("0").unwrap_err().kind,
            ErrorKind::Undefined { .. }
        ));
        Ok(())
    });
}

#[test]
fn a_logarithm_that_drops_out_keeps_its_domain() {
    use verin_kernel::ErrorKind;
    with_checked_ctx(|ctx| {
        let x = parse(ctx, "x");
        // The logarithm cancels from a numerator, and from a denominator.
        for (input, at_two) in [
            ("(log(x) + 1)**2 - log(x)**2 - 2*log(x)", "1"),
            ("y/((log(x) + 1)**2 - log(x)**2 - 2*log(x))", "y"),
        ] {
            let value = ctx.force(factor(ctx, parse(ctx, input))?)?;
            let at = |point| verin_rewriting::substitute(ctx, value, &[(x, parse(ctx, point))]);
            assert_eq!(at("2")?, parse(ctx, at_two), "{input}");
            assert!(
                matches!(at("0").unwrap_err().kind, ErrorKind::Undefined { .. }),
                "{input}"
            );
        }
        // One that stays in a factor needs no condition besides its own.
        let value = ctx.force(factor(ctx, parse(ctx, "log(x)**2 - 1"))?)?;
        assert!(!matches!(
            ctx.view(value)?,
            verin_kernel::NodeView::Guarded { .. }
        ));
        Ok(())
    });
}

#[test]
fn a_factorization_without_a_generator_keeps_its_domain() {
    use verin_kernel::NodeView;
    with_ctx(|ctx| {
        let one = factor(ctx, parse(ctx, "(log(x)+1)^2-log(x)^2-2*log(x)"))?;
        let NodeView::Guarded { value, .. } = ctx.view(one)? else {
            panic!("lost the logarithm's domain: {}", text(ctx, one));
        };
        assert_eq!(value, parse(ctx, "1"));
        // A factor still shows the logarithm, so nothing is added.
        let shown = factor(ctx, parse(ctx, "log(x)^2-1"))?;
        assert!(!matches!(ctx.view(shown)?, NodeView::Guarded { .. }));
        Ok(())
    });
}
