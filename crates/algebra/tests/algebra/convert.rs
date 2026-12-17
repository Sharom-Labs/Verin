//! The expression-polynomial bridge, seen through the operations.

use crate::support::*;

#[test]
fn powers_of_one_base_share_a_generator() {
    with_ctx(|ctx| {
        let (a, b) = (parse(ctx, "x-1"), parse(ctx, "x**(1/2)-1"));
        assert_eq!(text(ctx, gcd(ctx, a, b)?), "√x - 1");
        Ok(())
    });
}

#[test]
fn non_polynomial_parts_are_generators() {
    assert_eq!(
        after("(sin(x)+cos(x))**2", expand),
        "2·cos(x)·sin(x) + cos(x)² + sin(x)²"
    );
}

#[test]
fn expanded_polynomials_convert_back_unchanged() {
    with_ctx(|ctx| {
        let e = parse(ctx, "x**3*y - 2*x*y**2 + 5");
        assert_eq!(expand(ctx, e)?, e);
        Ok(())
    });
}
