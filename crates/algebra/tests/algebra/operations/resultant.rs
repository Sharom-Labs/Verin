//! `pseudo_remainder`, `subresultants`, `resultant`, `discriminant`, and
//! `gcd` with `I`.

use verin_api::*;
use verin_kernel::{Ctx, Error, ErrorKind, Expr, NodeView};

use crate::support::*;

/// The printed form of `expected` expanded, for comparing polynomials.
fn expanded(ctx: &Ctx<'_>, expected: &str) -> String {
    text(ctx, expand(ctx, parse(ctx, expected)).unwrap())
}

fn assert_result(operation: impl FnOnce(&Ctx<'_>) -> Result<Expr, Error>, expected: &str) {
    with_ctx(|ctx| {
        let result = operation(ctx)?;
        assert_eq!(text(ctx, result), expanded(ctx, expected));
        Ok(())
    });
}

fn is_kind<T>(result: Result<T, Error>, check: fn(&ErrorKind) -> bool) -> bool {
    result.is_err_and(|error| check(&error.kind))
}

fn pseudo_remainder(ctx: &Ctx<'_>, a: &str, b: &str, x: &str) -> Result<Expr, Error> {
    let (a, b, x) = (parse(ctx, a), parse(ctx, b), parse(ctx, x));
    ctx.pseudo_remainder(a, b, x, PseudoRemainderOptions::default())
}

fn resultant(ctx: &Ctx<'_>, a: &str, b: &str, x: &str) -> Result<Expr, Error> {
    let (a, b, x) = (parse(ctx, a), parse(ctx, b), parse(ctx, x));
    ctx.resultant(a, b, x, ResultantOptions::default())
}

fn discriminant(ctx: &Ctx<'_>, a: &str, x: &str) -> Result<Expr, Error> {
    let (a, x) = (parse(ctx, a), parse(ctx, x));
    ctx.discriminant(a, x, DiscriminantOptions::default())
}

#[test]
fn pseudo_remainders() {
    // 4 (x^2 + 1) = (2x - 1)(2x + 1) + 5.
    assert_result(|ctx| pseudo_remainder(ctx, "x**2 + 1", "2*x + 1", "x"), "5");
    // Rational contents: 9 * x^2/2 = q (3x + 1) + 1/2.
    assert_result(|ctx| pseudo_remainder(ctx, "x**2/2", "3*x + 1", "x"), "1/2");
    // In y, with x a coefficient: 4 (x y^2 + 1) = q (2y + x) + x^3 + 4.
    assert_result(
        |ctx| pseudo_remainder(ctx, "x*y**2 + 1", "2*y + x", "y"),
        "x**3 + 4",
    );
    // A divisor of higher degree leaves the dividend.
    assert_result(|ctx| pseudo_remainder(ctx, "x + y", "x**2", "x"), "x + y");
}

#[test]
fn pseudo_remainder_by_zero_is_undefined() {
    with_ctx(|ctx| {
        let result = pseudo_remainder(ctx, "x", "0", "x");
        assert!(is_kind(result, |kind| matches!(
            kind,
            ErrorKind::Undefined { .. }
        )));
        Ok(())
    });
}

#[test]
fn resultants() {
    assert_result(|ctx| resultant(ctx, "x**2 - y", "x - z", "x"), "z**2 - y");
    // c_a^n c_b^m res(A, B): (1/2) * 4 * (1/4 + 2) = 9/2.
    assert_result(|ctx| resultant(ctx, "x**2/2 + 1", "2*x - 1", "x"), "9/2");
    assert_result(
        |ctx| resultant(ctx, "(x + y)*(x - 1)", "(x + y)*z", "x"),
        "0",
    );
    // res(a, x - y) = (-1)^(3 * 1) a(y); swapping odd degrees negates.
    assert_result(|ctx| resultant(ctx, "x**3 + y", "x - y", "x"), "-y**3 - y");
    assert_result(|ctx| resultant(ctx, "x - y", "x**3 + y", "x"), "y**3 + y");
    // A variable the arguments do not use: res(a, b) = a^0 b^0 = 1.
    assert_result(|ctx| resultant(ctx, "y", "y + 1", "x"), "1");
    assert_result(|ctx| resultant(ctx, "0", "x", "x"), "0");
}

#[test]
fn discriminants() {
    assert_result(
        |ctx| discriminant(ctx, "a*x**2 + b*x + c", "x"),
        "b**2 - 4*a*c",
    );
    assert_result(
        |ctx| discriminant(ctx, "x**3 + p*x + q", "x"),
        "-4*p**3 - 27*q**2",
    );
    assert_result(|ctx| discriminant(ctx, "x**2/2 + x/3", "x"), "1/9");
    assert_result(|ctx| discriminant(ctx, "(x - 1)**2*(x + 2)", "x"), "0");
    with_ctx(|ctx| {
        let result = discriminant(ctx, "y + 1", "x");
        assert!(is_kind(result, |kind| matches!(
            kind,
            ErrorKind::InvalidArgument { .. }
        )));
        Ok(())
    });
}

/// `result` is `value` where `y ≠ 0` and undefined at `y = 0`.
fn assert_defined_off_zero(ctx: &Ctx<'_>, result: Expr, value: &str) -> Result<(), Error> {
    let (y, result) = (parse(ctx, "y"), ctx.force(result)?);
    let at = |point| verin_rewriting::substitute(ctx, result, &[(y, parse(ctx, point))]);
    assert_eq!(at("1")?, parse(ctx, value));
    assert!(is_kind(at("0"), |kind| matches!(
        kind,
        ErrorKind::Undefined { .. }
    )));
    Ok(())
}

#[test]
fn a_logarithm_that_drops_out_leaves_its_domain() {
    with_checked_ctx(|ctx| {
        let (a, b) = ("x + log(y)", "x + log(y) + 1");
        assert_defined_off_zero(ctx, discriminant(ctx, a, "x")?, "1")?;
        assert_defined_off_zero(ctx, resultant(ctx, a, b, "x")?, "1")?;
        assert_defined_off_zero(ctx, pseudo_remainder(ctx, b, a, "x")?, "1")?;
        let sequence = ctx.subresultants(
            parse(ctx, a),
            parse(ctx, b),
            parse(ctx, "x"),
            SubresultantsOptions::default(),
        )?;
        assert_eq!(sequence.len(), 3);
        assert_defined_off_zero(ctx, sequence[2], "1")?;
        // A logarithm that stays needs no condition besides its own.
        let kept = ctx.force(resultant(ctx, a, "x - z", "x")?)?;
        assert!(!matches!(ctx.view(kept)?, NodeView::Guarded { .. }));
        Ok(())
    });
}

#[test]
fn subresultant_sequences() {
    with_ctx(|ctx| {
        let (a, b, x) = (parse(ctx, "x - 1"), parse(ctx, "x**2 + 1"), parse(ctx, "x"));
        let sequence = ctx.subresultants(a, b, x, SubresultantsOptions::default())?;
        let printed: Vec<String> = sequence.iter().map(|&e| text(ctx, e)).collect();
        // The argument of larger degree comes first.
        assert_eq!(
            printed,
            [
                expanded(ctx, "x**2 + 1"),
                expanded(ctx, "x - 1"),
                "2".into()
            ]
        );
        let (a, b) = (parse(ctx, "x**2/2"), parse(ctx, "0"));
        let sequence = ctx.subresultants(b, a, x, SubresultantsOptions::default())?;
        assert_eq!(sequence.len(), 1);
        assert_eq!(text(ctx, sequence[0]), text(ctx, a));
        Ok(())
    });
}

#[test]
fn rational_subresultants_scale_by_homogeneity() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let (a, b) = (parse(ctx, "x**3/2 + y*x + 1"), parse(ctx, "3*x**2/4 - y"));
        let (a2, b2) = (parse(ctx, "x**3 + 2*y*x + 2"), parse(ctx, "3*x**2 - 4*y"));
        let scaled = ctx.subresultants(a, b, x, SubresultantsOptions::default())?;
        let integral = ctx.subresultants(a2, b2, x, SubresultantsOptions::default())?;
        assert_eq!(scaled.len(), integral.len());
        // S_j(a, b) = (1/2)^(n - j) (1/4)^(m - j) S_j(2a, 4b), m = 3, n = 2.
        let factors = ["1/2", "1/4", "1/32", "1/256"];
        for (index, (&s, &i)) in scaled.iter().zip(&integral).enumerate() {
            let expected = ctx.multiply(parse(ctx, factors[index]), i)?;
            assert_eq!(text(ctx, s), text(ctx, expand(ctx, expected)?));
        }
        Ok(())
    });
}

#[test]
fn the_variable_must_be_an_indeterminate() {
    with_ctx(|ctx| {
        for variable in ["x**2", "2*x", "I", "x + y"] {
            let result = resultant(ctx, "x**2 + 1", "x - 1", variable);
            assert!(
                is_kind(result, |kind| matches!(
                    kind,
                    ErrorKind::InvalidArgument { .. }
                )),
                "{variable}"
            );
        }
        Ok(())
    });
}

#[test]
fn a_numeric_root_is_a_coefficient_not_a_resultant_variable() {
    with_ctx(|ctx| {
        let result = resultant(ctx, "x**2 + 1", "x - 1", "sqrt(2)");
        assert!(is_kind(result, |kind| matches!(
            kind,
            ErrorKind::InvalidArgument { .. }
        )));
        Ok(())
    });
}

// This coefficient is exactly zero, but its unexpanded polynomial in
// the generator t = sqrt(2) is t² - 2.
const RADICAL_ZERO: &str = "((1 + sqrt(2))**2 - 3 - 2*sqrt(2))";

#[test]
fn a_vanishing_radical_coefficient_does_not_raise_the_divisors_degree() {
    // The divisor is x, not a quadratic.
    assert_result(
        |ctx| pseudo_remainder(ctx, "x**2", &format!("{RADICAL_ZERO}*x**2 + x"), "x"),
        "0",
    );
}

#[test]
fn a_vanishing_radical_coefficient_does_not_change_resultant_sign() {
    // res(1, x) = 1, not the signed linear-linear resultant.
    assert_result(
        |ctx| resultant(ctx, &format!("{RADICAL_ZERO}*x + 1"), "x", "x"),
        "1",
    );
}

#[test]
fn a_vanishing_radical_coefficient_uses_the_quadratic_discriminant() {
    assert_result(
        |ctx| discriminant(ctx, &format!("{RADICAL_ZERO}*x**3 + 2*x**2 + 1"), "x"),
        "-8",
    );
}

#[test]
fn a_vanishing_radical_coefficient_does_not_reorder_the_subresultants() {
    with_ctx(|ctx| {
        let a = parse(ctx, "x**2 + 1");
        let b = parse(ctx, &format!("{RADICAL_ZERO}*x**3 + x + 1"));
        let sequence = ctx.subresultants(a, b, parse(ctx, "x"), SubresultantsOptions::default())?;
        // The quadratic comes first and its remainder modulo x + 1 is 2.
        assert_eq!(sequence, vec![a, parse(ctx, "x + 1"), parse(ctx, "2")]);
        Ok(())
    });
}

#[test]
fn a_subresultant_that_disappears_after_radical_reduction_is_not_listed_as_nonzero() {
    with_ctx(|ctx| {
        let a = parse(ctx, "x**2 - 2");
        let b = parse(ctx, "x - sqrt(2)");
        let result = ctx.subresultants(a, b, parse(ctx, "x"), SubresultantsOptions::default());
        // The two polynomials share x - sqrt(2). A sequence with an extra
        // constant member from the formal calculation would be wrong.
        match result {
            Ok(sequence) => assert_eq!(sequence, vec![a, b]),
            Err(error) => assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. })),
        }
        Ok(())
    });
}

#[test]
fn gaussian_coefficients() {
    assert_result(|ctx| resultant(ctx, "x**2 + 1", "x - I", "x"), "0");
    assert_result(|ctx| resultant(ctx, "x - I", "x + I", "x"), "2*I");
    assert_result(|ctx| discriminant(ctx, "x**2 + 2*I*x - 1", "x"), "0");
    assert_result(|ctx| pseudo_remainder(ctx, "x**2 + 1", "x - I", "x"), "0");
}

/// `gcd(left, right)` printed equals `expected` expanded.
fn assert_gcd(left: &str, right: &str, expected: &str) {
    assert_result(
        |ctx| gcd(ctx, parse(ctx, left), parse(ctx, right)),
        expected,
    );
}

#[test]
fn gcd_over_the_gaussian_rationals() {
    assert_gcd("x**2 + 1", "x - I", "x - I");
}

#[test]
fn gaussian_gcds_normalize_the_leading_coefficient() {
    assert_gcd("x**2 + 1", "I*x + 1", "x - I");
}

#[test]
fn multivariate_gcd_over_the_gaussian_rationals() {
    assert_gcd("(x + I*y)*(x + 1)", "(x + I*y)*(x - 1)", "x + I*y");
}

#[test]
fn factored_gaussian_gcd_preserves_content_and_normalizes_the_unit() {
    assert_gcd(
        "3*(-x + I*y)*(I*z + x^2)",
        "3*(-x + I*y)*(I*z + x^3 + y)",
        "3*x - 3*I*y",
    );
}

#[test]
fn factored_gaussian_gcd_keeps_common_cofactor_content() {
    assert_gcd(
        "(x + I*y)*((1 + I)*z + 1 + I)",
        "(x + I*y)*((1 + I)*z + 2 + 2*I)",
        "(1 + I)*x + (-1 + I)*y",
    );
}

#[test]
fn gaussian_contents() {
    // gcd(2, 1 + I) = 1 + I.
    assert_gcd("2*x + 2", "(1 + I)*(x + 1)", "(1 + I)*(x + 1)");
}

#[test]
fn gaussian_denominators() {
    // gcd(x/2, I*x/3) = x/6.
    assert_gcd("x/2", "I*x/3", "x/6");
}

#[test]
fn parts_that_depend_on_the_variable_are_not_coefficients() {
    with_ctx(|ctx| {
        assert!(super::is_not_polynomial(resultant(
            ctx,
            "sin(x)*y + x",
            "x - 1",
            "x"
        )));
        Ok(())
    });
}

/// A coefficient that cancels still says where the input was defined.
#[test]
fn a_cancelled_coefficient_leaves_its_domain() {
    with_ctx(|ctx| {
        let guarded = |e: Expr| {
            assert!(
                matches!(ctx.view(e).unwrap(), verin_kernel::NodeView::Guarded { .. }),
                "{}",
                text(ctx, e)
            );
        };
        guarded(discriminant(ctx, "x + log(y)", "x")?);
        guarded(pseudo_remainder(ctx, "x*log(y) + log(y)", "x + 1", "x")?);
        // Where the result shows the coefficient, nothing is added.
        let kept = resultant(ctx, "x + log(y)", "x", "x")?;
        assert!(!matches!(
            ctx.view(kept)?,
            verin_kernel::NodeView::Guarded { .. }
        ));
        Ok(())
    });
}
