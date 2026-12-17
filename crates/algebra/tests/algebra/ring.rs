//! Multivariate gcd and square-free decomposition, seen through `gcd` and
//! `factor`.

use crate::support::*;

#[test]
fn contents_in_the_main_variable_are_found() {
    with_ctx(|ctx| {
        let (a, b) = (parse(ctx, "(y+1)*(x+2)"), parse(ctx, "(y+1)*(x+3)"));
        assert_eq!(text(ctx, gcd(ctx, a, b)?), "y + 1");
        Ok(())
    });
}

#[test]
fn three_variables() {
    with_ctx(|ctx| {
        let a = expand(ctx, parse(ctx, "(x+y+z)*(x-y)"))?;
        let b = expand(ctx, parse(ctx, "(x+y+z)*(x+z)"))?;
        assert_eq!(text(ctx, gcd(ctx, a, b)?), "x + y + z");
        Ok(())
    });
}

#[test]
fn square_free_parts_are_found_in_several_variables() {
    with_ctx(|ctx| {
        let e = expand(ctx, parse(ctx, "(x+y)**3*(x-y)"))?;
        assert_eq!(text(ctx, factor(ctx, e)?), "(x - y)·(x + y)³");
        Ok(())
    });
}
