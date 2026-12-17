//! `sinh`, `cosh`, `tanh`: values at zero, parity, and at logarithms of
//! rationals.

use super::*;

fn shown(ctx: &Ctx<'_>, text: &str) -> String {
    line(ctx, parse(ctx, text))
}

#[test]
fn values_and_parity() {
    with_ctx(|ctx| {
        for (input, expected) in [
            ("sinh(0)", "0"),
            ("cosh(0)", "1"),
            ("tanh(0)", "0"),
            ("sinh(-x)", "-sinh(x)"),
            ("cosh(-x)", "cosh(x)"),
            ("tanh(-2*x)", "-tanh(2·x)"),
            ("cosh(-3)", "cosh(3)"),
            ("sinh(x)", "sinh(x)"),
        ] {
            assert_eq!(shown(ctx, input), expected, "{input}");
        }
        Ok(())
    })
}

#[test]
fn at_logarithms_of_rationals() {
    with_ctx(|ctx| {
        for (input, expected) in [
            ("cosh(log(2))", "5/4"),
            ("sinh(log(2))", "3/4"),
            ("tanh(log(2))", "3/5"),
            ("sinh(log(1/2))", "-3/4"),
            ("cosh(log(-1/2))", "-5/4"),
            ("tanh(log(3))", "4/5"),
            ("sinh(log(x))", "sinh(log(x))"),
        ] {
            assert_eq!(shown(ctx, input), expected, "{input}");
        }
        Ok(())
    })
}
