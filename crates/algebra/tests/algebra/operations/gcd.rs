use super::is_not_polynomial;
use crate::support::*;

fn gcd_of(left: &str, right: &str) -> String {
    with_ctx(|ctx| {
        let (a, b) = (parse(ctx, left), parse(ctx, right));
        Ok(text(ctx, gcd(ctx, a, b)?))
    })
}

#[test]
fn univariate_gcds_keep_the_integer_content() {
    assert_eq!(gcd_of("2*x+2", "4*x**2-4"), "2·x + 2");
    assert_eq!(gcd_of("x**2-1", "x**2+2*x+1"), "x + 1");
}

#[test]
fn rational_contents_take_numerator_gcd_over_denominator_lcm() {
    assert_eq!(gcd_of("x/2", "x/3"), "x/6");
}

#[test]
fn multivariate_gcds() {
    assert_eq!(gcd_of("x**2*y+x*y", "x*y**2+y**2"), "x·y + y");
    assert_eq!(gcd_of("x**2-y**2", "x**2+2*x*y+y**2"), "x + y");
}

#[test]
fn coprime_polynomials_have_gcd_one() {
    assert_eq!(gcd_of("x+1", "x+2"), "1");
    assert_eq!(gcd_of("x", "y"), "1");
}

#[test]
fn zero_is_the_identity() {
    assert_eq!(gcd_of("0", "-3*x-3"), "3·x + 3");
    assert_eq!(gcd_of("0", "0"), "0");
}

#[test]
fn rational_functions_are_not_polynomials() {
    with_ctx(|ctx| {
        let (a, b) = (parse(ctx, "1/(x+1)"), parse(ctx, "x"));
        assert!(is_not_polynomial(gcd(ctx, a, b)));
        Ok(())
    });
}

#[test]
fn factored_gcd_keeps_content_and_distinguishes_affine_associates() {
    with_ctx(|ctx| {
        let cases = [
            ("(x-y)^2*(x/2+y/2)^3", "(x-y)^2*(x/3-y/3+1)^2", "(x-y)^2/72"),
            (
                "(x+y)^4*(2*x-2*y)^3/9",
                "(x+y)^4*(3*x+3*y+3)^2/4",
                "(x+y)^4/36",
            ),
            ("(x-y)^2*(x+y)^4", "(x-y)^2*(-x-y)^3", "(x-y)^2*(x+y)^3"),
        ];
        for (left, right, expected) in cases {
            let actual = gcd(ctx, parse(ctx, left), parse(ctx, right))?;
            let expected = parse(ctx, expected);
            assert_eq!(text(ctx, actual), text(ctx, expand(ctx, expected)?));
        }
        Ok(())
    });
}

#[test]
fn gcd_of_high_powers_does_not_require_expanding_coprime_bases() {
    with_ctx(|ctx| {
        let left = parse(ctx, "(x-y)*(x+y+1)^137");
        let right = parse(ctx, "(x-y)*(x+y+2)^149");
        assert_eq!(
            text(ctx, gcd(ctx, left, right)?),
            text(ctx, parse(ctx, "x-y"))
        );
        Ok(())
    });
}

#[test]
fn shifted_nonlinear_cofactors_share_only_their_rational_content() {
    with_ctx(|ctx| {
        let left = parse(ctx, "(x^2-1)*(2*x*y+6)");
        let right = parse(ctx, "(x^2-1)*(2*x*y-12)");
        let expected = parse(ctx, "2*x^2-2");
        assert_eq!(text(ctx, gcd(ctx, left, right)?), text(ctx, expected));
        Ok(())
    });
}
