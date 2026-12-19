//! `arcsin`, `arccos`, `arctan`, `arctan_xy`, `arsinh`, `arcosh`, `artanh`:
//! exact values, parity, poles, and the compositions that are sound
//! everywhere.

use super::*;

/// Parses `text` and prints the constructed result on one line.
fn shown(ctx: &Ctx<'_>, text: &str) -> String {
    line(ctx, parse(ctx, text))
}

fn check(ctx: &Ctx<'_>, cases: &[(&str, &str)]) {
    for (input, expected) in cases {
        assert_eq!(shown(ctx, input), *expected, "{input}");
    }
}

fn undefined(ctx: &Ctx<'_>, text: &str) -> bool {
    matches!(
        verin_parsing::parse(ctx, text, false),
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        })
    )
}

#[test]
fn arcsin_table_and_parity() {
    with_ctx(|ctx| {
        check(
            ctx,
            &[
                ("arcsin(0)", "0"),
                ("arcsin(1/2)", "π/6"),
                ("arcsin(sqrt(2)/2)", "π/4"),
                ("arcsin(1/sqrt(2))", "π/4"),
                ("arcsin(sqrt(3)/2)", "π/3"),
                ("arcsin(1)", "π/2"),
                ("arcsin(-1/2)", "-π/6"),
                ("arcsin(-1)", "-π/2"),
                ("arcsin(-x)", "-arcsin(x)"),
                ("arcsin(1/3)", "arcsin(1/3)"),
                ("arcsin(2)", "arcsin(2)"),
            ],
        );
        Ok(())
    })
}

#[test]
fn arccos_table_and_reflection() {
    with_ctx(|ctx| {
        check(
            ctx,
            &[
                ("arccos(1)", "0"),
                ("arccos(sqrt(3)/2)", "π/6"),
                ("arccos(1/2)", "π/3"),
                ("arccos(0)", "π/2"),
                ("arccos(-1/2)", "2·π/3"),
                ("arccos(-sqrt(2)/2)", "3·π/4"),
                ("arccos(-1)", "π"),
                // π - arccos(x) for negative numbers only.
                ("arccos(-1/3)", "-arccos(1/3) + π"),
                ("arccos(-x)", "arccos(-x)"),
            ],
        );
        Ok(())
    })
}

#[test]
fn arctan_table_parity_and_poles() {
    with_ctx(|ctx| {
        check(
            ctx,
            &[
                ("arctan(0)", "0"),
                ("arctan(sqrt(3)/3)", "π/6"),
                ("arctan(1/sqrt(3))", "π/6"),
                ("arctan(1)", "π/4"),
                ("arctan(sqrt(3))", "π/3"),
                ("arctan(-1)", "-π/4"),
                ("arctan(-x)", "-arctan(x)"),
                ("arctan(2)", "arctan(2)"),
            ],
        );
        assert!(undefined(ctx, "arctan(I)"));
        assert!(undefined(ctx, "arctan(-I)"));
        Ok(())
    })
}

#[test]
fn arctan2_quadrants() {
    with_ctx(|ctx| {
        check(
            ctx,
            &[
                ("arctan(x=1, y=1)", "π/4"),
                ("arctan(x=-1, y=1)", "3·π/4"),
                ("arctan(x=-1, y=-1)", "-3·π/4"),
                ("arctan(x=1, y=-1)", "-π/4"),
                ("arctan(x=1, y=0)", "0"),
                ("arctan(x=-1, y=0)", "π"),
                ("arctan(x=0, y=1)", "π/2"),
                ("arctan(x=0, y=-2)", "-π/2"),
                ("arctan(x=3, y=2)", "arctan(x=3, y=2)"),
                ("arctan(x=-3, y=2)", "arctan(x=-3, y=2)"),
                ("arctan(x=x, y=x)", "arctan(x=x, y=x)"),
            ],
        );
        assert!(undefined(ctx, "arctan(x=0, y=0)"));
        Ok(())
    })
}

#[test]
fn arctan2_right_half_plane_needs_real_arguments() {
    with_ctx(|ctx| {
        let p = member(ctx, "p", "PositiveReals");
        let r = member(ctx, "r", "Reals");
        let z = symbol(ctx, "z");
        let named = ctx.registry().function("arctan_xy").unwrap();
        let reduced = ctx.construct(named, &[p, r])?;
        assert_eq!(line(ctx, reduced), "arctan(r/p)");
        // y not known real: arctan(z/p) would be defined where arctan_xy is not.
        let kept = ctx.construct(named, &[p, z])?;
        assert_eq!(line(ctx, kept), "arctan(x=p, y=z)");
        Ok(())
    })
}

#[test]
fn inverse_hyperbolic_values() {
    with_ctx(|ctx| {
        check(
            ctx,
            &[
                ("arsinh(0)", "0"),
                ("arsinh(-x)", "-arsinh(x)"),
                ("arcosh(1)", "0"),
                ("arcosh(1/2)", "π·ⅈ/3"),
                ("arcosh(0)", "π·ⅈ/2"),
                ("arcosh(-1/2)", "2·π·ⅈ/3"),
                ("arcosh(-sqrt(3)/2)", "5·π·ⅈ/6"),
                ("arcosh(-1)", "π·ⅈ"),
                ("arcosh(-x)", "arcosh(-x)"),
                ("arcosh(2)", "arcosh(2)"),
                ("artanh(0)", "0"),
                ("artanh(-x)", "-artanh(x)"),
            ],
        );
        assert!(undefined(ctx, "artanh(1)"));
        assert!(undefined(ctx, "artanh(-1)"));
        Ok(())
    })
}

#[test]
fn function_after_inverse() {
    with_ctx(|ctx| {
        check(
            ctx,
            &[
                ("sin(arcsin(x))", "x"),
                ("cos(arccos(x))", "x"),
                ("tan(arctan(x))", "x  (x² + 1 ≠ 0)"),
                ("sinh(arsinh(x))", "x"),
                ("cosh(arcosh(x))", "x"),
                ("tanh(artanh(x))", "x  (-x² + 1 ≠ 0)"),
                // Sound only on a strip: kept.
                ("arcsin(sin(x))", "arcsin(sin(x))"),
                ("arctan(tan(x))", "arctan(tan(x))"),
                ("arsinh(sinh(x))", "arsinh(sinh(x))"),
            ],
        );
        // Real arguments prove 1 + r² ≠ 0.
        let r = member(ctx, "r", "Reals");
        let arctan = ctx.registry().function("arctan").unwrap();
        let inner = ctx.construct(arctan, &[r])?;
        assert_eq!(call(ctx, BuiltinFunction::Tan, inner)?, r);
        Ok(())
    })
}

#[test]
fn reciprocal_spellings_construct_powers() {
    with_ctx(|ctx| {
        check(
            ctx,
            &[
                ("sec(x)", "1/cos(x)"),
                ("csc(x)", "1/sin(x)"),
                ("cot(x)", "cos(x)/sin(x)"),
                ("sech(x)", "1/cosh(x)"),
                ("csch(x)", "1/sinh(x)"),
                ("coth(x)", "cosh(x)/sinh(x)"),
                // cot(π/2) is cos/sin: zero, not undefined.
                ("cot(pi/2)", "0"),
                ("sec(0)", "1"),
            ],
        );
        assert!(undefined(ctx, "csc(0)"));
        Ok(())
    })
}
