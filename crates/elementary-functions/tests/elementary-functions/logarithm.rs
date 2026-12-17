use super::*;

fn exp(ctx: &Ctx<'_>, e: Expr) -> Expr {
    call(ctx, BuiltinFunction::Exp, e).unwrap()
}

fn log(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    call(ctx, BuiltinFunction::Log, e)
}

#[test]
fn logarithm_of_zero_is_undefined() {
    with_ctx(|ctx| {
        assert!(is_undefined(log(ctx, int(ctx, 0))));
        // Also when zero only shows after construction.
        let x = symbol(ctx, "x");
        let difference = ctx.add(x, negate(ctx, x))?;
        assert!(is_undefined(log(ctx, difference)));
        Ok(())
    })
}

#[test]
fn exact_values() {
    with_ctx(|ctx| {
        assert_eq!(log(ctx, int(ctx, 1))?, int(ctx, 0));
        assert_eq!(log(ctx, constant(ctx, "E"))?, int(ctx, 1));
        assert_eq!(log(ctx, int(ctx, -1))?, ctx.multiply(pi(ctx), i(ctx))?);
        // Powers of -1 with exponent in (-1, 1]: log((-1)^f) = fπi.
        let pi_i = |numerator, denominator| {
            ctx.multiply(pi_times(ctx, numerator, denominator), i(ctx))
                .unwrap()
        };
        let minus_one = |numerator, denominator| {
            ctx.power(int(ctx, -1), fraction(ctx, numerator, denominator))
                .unwrap()
        };
        assert_eq!(log(ctx, i(ctx))?, pi_i(1, 2));
        assert_eq!(log(ctx, negate(ctx, i(ctx)))?, pi_i(-1, 2));
        assert_eq!(log(ctx, minus_one(1, 3))?, pi_i(1, 3));
        assert_eq!(log(ctx, minus_one(-1, 3))?, pi_i(-1, 3));
        assert_eq!(log(ctx, minus_one(5, 6))?, pi_i(5, 6));
        // Not with another coefficient: log(2I) is kept.
        let twice = log(ctx, ctx.multiply(int(ctx, 2), i(ctx))?)?;
        assert!(
            matches!(ctx.view(twice)?, NodeView::Call { function, .. } if function == BuiltinFunction::Log.id())
        );
        let two = log(ctx, int(ctx, 2))?;
        assert!(matches!(ctx.view(two)?, NodeView::Call { .. }));
        Ok(())
    })
}

#[test]
fn logarithm_of_exponential_needs_the_principal_strip() {
    with_ctx(|ctx| {
        let r = member(ctx, "r", "Reals");
        assert_eq!(log(ctx, exp(ctx, r))?, r);
        // A complex z may wind: kept.
        let z = symbol(ctx, "z");
        let kept = log(ctx, exp(ctx, z))?;
        assert_ne!(kept, z);
        // r + q·π·i with -1 < q ≤ 1 is inside the strip.
        let i = i(ctx);
        let shift = ctx.add(r, ctx.multiply(pi_times(ctx, 1, 3), i)?)?;
        assert_eq!(log(ctx, exp(ctx, shift))?, shift);
        // exp reduces r + 3πi/2 to r - πi/2, which log returns.
        let far = ctx.add(r, ctx.multiply(pi_times(ctx, 3, 2), i)?)?;
        let near = ctx.add(r, ctx.multiply(pi_times(ctx, -1, 2), i)?)?;
        assert_eq!(log(ctx, exp(ctx, far))?, near);
        Ok(())
    })
}
