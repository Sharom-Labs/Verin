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
