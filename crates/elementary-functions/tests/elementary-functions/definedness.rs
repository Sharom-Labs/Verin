use super::*;

/// The functions defined everywhere: a call drops like a symbol, so
/// `f(x)⁰`, `0·f(x)`, and `f(x) - f(x)` need nothing, and `f(x)·f(x)⁻¹`
/// only `f(x) ≠ 0` (nothing when the facts prove it, as for `exp`).
#[test]
fn total_calls_cancel() {
    with_ctx(|ctx| {
        let (zero, one, minus_one) = (int(ctx, 0), int(ctx, 1), int(ctx, -1));
        for name in [
            "exp",
            "sin",
            "cos",
            "sinh",
            "cosh",
            "arcsin",
            "arccos",
            "arsinh",
            "arcosh",
            "abs",
            "conjugate",
            "real_part",
            "imaginary_part",
            "sign",
        ] {
            let u = parse(ctx, &format!("{name}(x)"));
            assert_eq!(ctx.power(u, zero)?, one, "{name}");
            assert_eq!(ctx.multiply(zero, u)?, zero, "{name}");
            assert_eq!(ctx.add(u, ctx.multiply(minus_one, u)?)?, zero, "{name}");
            let cancelled = ctx.multiply(u, ctx.power(u, minus_one)?)?;
            let expected = match name {
                "exp" => one,
                _ => guarded(ctx, one, &[not_equal_zero(ctx, u)]),
            };
            assert_eq!(cancelled, expected, "{name}");
        }
        // The case that showed it, from a derivative of exp(ⅈ(t² - π))^t.
        let u = parse(ctx, "exp(I*(t**2 - pi))");
        assert_eq!(ctx.multiply(u, ctx.power(u, minus_one)?)?, one);
        Ok(())
    })
}

/// A call with poles is only defined where its arguments allow: it is
/// never dropped without knowing those points.
#[test]
fn partial_calls_are_kept() {
    with_ctx(|ctx| {
        let zero = int(ctx, 0);
        for name in ["log", "tan", "tanh", "arctan", "artanh", "phase"] {
            let u = parse(ctx, &format!("{name}(x)"));
            let NodeView::Call { arguments, .. } = ctx.view(ctx.power(u, zero)?)? else {
                panic!("{name}(x)⁰ was dropped");
            };
            assert_eq!(arguments, &[u, zero], "{name}");
        }
        // Through a total call, the inner requirement remains.
        let inner = parse(ctx, "exp(1/x)");
        let x = symbol(ctx, "x");
        assert_eq!(
            ctx.power(inner, zero)?,
            guarded(ctx, int(ctx, 1), &[not_equal_zero(ctx, x)])
        );
        Ok(())
    })
}
