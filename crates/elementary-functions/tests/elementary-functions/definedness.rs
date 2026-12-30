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

/// A call that is defined where some expression is not zero leaves that
/// condition when it is dropped.
#[test]
fn partial_calls_leave_their_condition() {
    with_ctx(|ctx| {
        let (zero, one, minus_one) = (int(ctx, 0), int(ctx, 1), int(ctx, -1));
        for (name, base) in [
            ("log", "x"),
            ("tan", "cos(x)"),
            ("tanh", "cosh(x)"),
            ("arctan", "1 + x**2"),
            ("artanh", "1 - x**2"),
        ] {
            let u = parse(ctx, &format!("{name}(x)"));
            let defined = not_equal_zero(ctx, parse(ctx, base));
            let expect = |value| guarded(ctx, value, &[defined]);
            assert_eq!(ctx.multiply(zero, u)?, expect(zero), "{name}");
            assert_eq!(ctx.power(u, zero)?, expect(one), "{name}");
            let negated = ctx.multiply(minus_one, u)?;
            assert_eq!(ctx.add(u, negated)?, expect(zero), "{name}");
        }
        member(ctx, "p", "PositiveReals");
        let gamma = parse(ctx, "gamma_function(p)");
        assert_eq!(ctx.multiply(zero, gamma)?, zero);
        Ok(())
    })
}

/// A call whose poles no condition describes is never dropped.
#[test]
fn partial_calls_are_kept() {
    with_ctx(|ctx| {
        let zero = int(ctx, 0);
        for name in ["gamma_function", "phase"] {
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

#[test]
fn a_real_hyperbolic_tangent_can_cancel_without_a_guard() {
    with_ctx(|ctx| {
        member(ctx, "r", "Reals");
        let u = parse(ctx, "tanh(r)");
        assert_eq!(ctx.multiply(int(ctx, 0), u)?, int(ctx, 0));
        Ok(())
    })
}

/// `log u` is defined wherever `u ≠ 0`: with the facts proving it, the call
/// drops with no condition (`log(3)⁰` is `1`, `log(3)·log(3)⁻¹` is `1`).
#[test]
fn a_logarithm_of_a_nonzero_argument_drops() {
    with_ctx(|ctx| {
        let (zero, one, minus_one) = (int(ctx, 0), int(ctx, 1), int(ctx, -1));
        for input in ["log(3)", "log(5/7)"] {
            let u = parse(ctx, input);
            assert_eq!(ctx.power(u, zero)?, one, "{input}");
            assert_eq!(ctx.multiply(u, ctx.power(u, minus_one)?)?, one, "{input}");
        }
        // log(3) > 0, so the outer call is defined; its sign is not known,
        // so a reciprocal still asks for log(log(3)) ≠ 0.
        assert_eq!(ctx.power(parse(ctx, "log(log(3))"), zero)?, one);
        Ok(())
    })
}
