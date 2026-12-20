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

#[test]
fn exact_imaginary_angles_use_the_circular_table() {
    with_ctx(|ctx| {
        for (input, expected) in [
            ("sinh(pi*I/2)", "I"),
            ("sinh(-7*pi*I/6)", "I/2"),
            ("cosh(4*pi*I/3)", "-1/2"),
            ("cosh(pi*I)", "-1"),
            ("tanh(9*pi*I/4)", "I"),
            ("tanh(-5*pi*I/4)", "-I"),
        ] {
            assert_eq!(parse(ctx, input), parse(ctx, expected), "{input}");
        }
        Ok(())
    })
}

#[test]
fn hyperbolic_tangent_rejects_its_imaginary_poles() {
    with_ctx(|ctx| {
        for input in ["tanh(pi*I/2)", "tanh(-3*pi*I/2)", "tanh(15*pi*I/2)"] {
            assert!(
                matches!(
                    verin_parsing::parse(ctx, input, false),
                    Err(Error {
                        kind: ErrorKind::Undefined { .. },
                        ..
                    })
                ),
                "{input}"
            );
        }
        Ok(())
    })
}
