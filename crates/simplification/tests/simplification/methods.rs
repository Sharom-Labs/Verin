//! What each method simplifies, and what it leaves alone because a fact
//! is missing.
use crate::support::*;
use cedar::{SimplificationOperations, SimplifyOptions};

#[test]
fn pythagorean_identities() {
    with_ctx(|ctx| {
        for (input, expected) in [
            ("sin(x)^2 + cos(x)^2", "1"),
            ("3*sin(x)^2 + 3*cos(x)^2 + y", "y + 3"),
        ] {
            let result = ctx.simplify(parse(ctx, input), cedar::SimplifyOptions::default())?;
            assert_eq!(text(ctx, result), expected, "{input}");
        }
        Ok(())
    });
}

#[test]
fn rearranged_and_hyperbolic_pythagorean_identities() {
    with_ctx(|ctx| {
        for (input, expected) in [("1 - sin(x)^2", "cos(x)²"), ("cosh(x)^2 - sinh(x)^2", "1")] {
            let result = ctx.simplify(parse(ctx, input), cedar::SimplifyOptions::default())?;
            assert_eq!(text(ctx, result), expected, "{input}");
        }
        Ok(())
    });
}

#[test]
fn double_angles_and_tangent() {
    assert_eq!(simplified(&[], "2*sin(x)*cos(x)"), "sin(2·x)");
    assert_eq!(simplified(&[], "cos(x)^2 - sin(x)^2"), "cos(2·x)");
    assert_eq!(simplified(&[], "sin(x)/cos(x)"), "tan(x)");
}

#[test]
fn exponentials_and_logarithms() {
    assert_eq!(simplified(&[], "exp(x)*exp(y)"), "exp(x + y)");
    assert_eq!(
        simplified(&[("p", "PositiveReals")], "log(p) + log(y)"),
        "log(p·y)"
    );
    // Complex arguments: log(x) + log(y) ≠ log(x·y) at x = y = -1.
    assert_eq!(simplified(&[], "log(x) + log(y)"), "log(x) + log(y)");
    assert_eq!(simplified(&[], "exp(2*log(x))"), "x²  (x ≠ 0)");
    assert_eq!(
        simplified(&[("p", "PositiveReals")], "exp(a*log(p))"),
        "p^a"
    );
}

#[test]
fn powers_only_where_valid() {
    assert_eq!(
        simplified(
            &[("p", "PositiveReals"), ("q", "PositiveReals")],
            "sqrt(p)*sqrt(q)"
        ),
        "√(p·q)"
    );
    assert_eq!(simplified(&[], "sqrt(x)*sqrt(y)"), "√x·√y");
    assert_eq!(simplified(&[("t", "Reals")], "sqrt(t^2)"), "|t|");
    assert_eq!(simplified(&[], "sqrt(z^2)"), "√(z²)");
}

#[test]
fn rational_normalization_keeps_holes() {
    assert_eq!(simplified(&[], "(x^2 - 1)/(x - 1)"), "x + 1  (x ≠ 1)");
    assert_eq!(simplified(&[], "x^2 + 2*x + 1"), "(x + 1)²");
}

#[test]
fn collecting_terms() {
    assert_eq!(simplified(&[], "a*x + b*x + c"), "c + x·(a + b)");
}

#[test]
fn fu_contracts_circular_but_not_hyperbolic_angles() {
    with_ctx(|ctx| {
        for (input, expected) in [
            ("3*sin(x) - 4*sin(x)^3", "sin(3*x)"),
            ("sin(x)^4 - cos(x)^4 + cos(x)^2", "sin(x)^2"),
            ("cos(x)*cos(y) + sin(x)*sin(y)", "cos(x-y)"),
            ("cosh(x)^2 - sinh(x)^2", "cosh(x)^2 - sinh(x)^2"),
        ] {
            let options = SimplifyOptions {
                method: methods(&["trig.fu"]),
                ..Default::default()
            };
            assert_eq!(
                ctx.simplify(parse(ctx, input), options)?,
                parse(ctx, expected),
                "{input}"
            );
        }
        Ok(())
    });
}
