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
fn factored_inputs_keep_rational_content_and_recover_hidden_common_factors() {
    with_ctx(|ctx| {
        let lhs = parse(ctx, "(1-x-y)*(z^2-1)/2");
        let rhs = parse(ctx, "(1-x-y)*(z^2+2*z+1)/3");
        let expanded = expand(ctx, parse(ctx, "(x*z+y*z+x+y-z-1)/6"))?;
        assert_eq!(gcd(ctx, lhs, rhs)?, expanded);
        assert_eq!(gcd(ctx, rhs, lhs)?, expanded);
        let positive = expand(ctx, parse(ctx, "(x*z^2+y*z^2-x-y-z^2+1)/2"))?;
        assert_eq!(gcd(ctx, lhs, lhs)?, positive);
        let zero = parse(ctx, "(1-x-y)*(z^2-1-(z-1)*(z+1))");
        assert_eq!(gcd(ctx, zero, lhs)?, positive);
        assert_eq!(gcd(ctx, zero, zero)?, parse(ctx, "0"));
        Ok(())
    });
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
        let a = parse(ctx, "(x+y)/(z+1)");
        let b = parse(ctx, "(x+y)*(x-z)");
        assert!(is_not_polynomial(gcd(ctx, a, b)));
        Ok(())
    });
}
