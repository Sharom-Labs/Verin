use super::*;

fn exp(ctx: &Ctx<'_>, e: Expr) -> Expr {
    call(ctx, BuiltinFunction::Exp, e).unwrap()
}

fn log(ctx: &Ctx<'_>, e: Expr) -> Expr {
    call(ctx, BuiltinFunction::Log, e).unwrap()
}

#[test]
fn exact_values() {
    with_ctx(|ctx| {
        assert_eq!(exp(ctx, int(ctx, 0)), int(ctx, 1));
        assert_eq!(exp(ctx, int(ctx, 1)), constant(ctx, "E"));
        let two = exp(ctx, int(ctx, 2));
        assert!(matches!(ctx.view(two)?, NodeView::Call { .. }));
        Ok(())
    })
}

#[test]
fn exponential_of_logarithm_keeps_the_requirement() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let expected = guarded(ctx, x, &[not_equal_zero(ctx, x)]);
        assert_eq!(exp(ctx, log(ctx, x)), expected);
        // No guard when the facts prove x ≠ 0.
        let p = member(ctx, "p", "PositiveReals");
        assert_eq!(exp(ctx, log(ctx, p)), p);
        assert_eq!(exp(ctx, log(ctx, int(ctx, 3))), int(ctx, 3));
        Ok(())
    })
}

#[test]
fn multiples_of_pi_i() {
    with_ctx(|ctx| {
        let i = i(ctx);
        let at = |numerator, denominator| {
            let angle = ctx
                .multiply(pi_times(ctx, numerator, denominator), i)
                .unwrap();
            exp(ctx, angle)
        };
        assert_eq!(at(1, 1), int(ctx, -1));
        assert_eq!(at(2, 1), int(ctx, 1));
        assert_eq!(at(-7, 1), int(ctx, -1));
        assert_eq!(at(1, 2), i);
        assert_eq!(at(-1, 2), negate(ctx, i));
        assert_eq!(at(5, 2), i);
        // Every rational multiple constructs a reduced power of -1.
        let minus_one = |numerator, denominator| {
            ctx.power(int(ctx, -1), fraction(ctx, numerator, denominator))
                .unwrap()
        };
        assert_eq!(at(1, 3), minus_one(1, 3));
        assert_eq!(at(7, 3), minus_one(1, 3));
        assert_eq!(at(-1, 3), negate(ctx, minus_one(2, 3)));
        assert_eq!(at(5, 4), negate(ctx, minus_one(1, 4)));
        assert_eq!(at(-13, 6), negate(ctx, minus_one(5, 6)));
        Ok(())
    })
}

#[test]
fn periodicity_with_symbols() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let i = i(ctx);
        let shifted = |numerator| {
            let angle = ctx.multiply(pi_times(ctx, numerator, 1), i).unwrap();
            exp(ctx, ctx.add(x, angle).unwrap())
        };
        assert_eq!(shifted(2), exp(ctx, x));
        assert_eq!(shifted(-4), exp(ctx, x));
        assert_eq!(shifted(1), negate(ctx, exp(ctx, x)));
        // 2πi·n for an integer n is a whole number of periods.
        let n = member(ctx, "n", "Integers");
        let turns = ctx.multiply(ctx.multiply(pi_times(ctx, 2, 1), i)?, n)?;
        assert_eq!(exp(ctx, ctx.add(x, turns)?), exp(ctx, x));
        // Not for a complex n.
        let z = symbol(ctx, "z");
        let not_turns = ctx.multiply(ctx.multiply(pi_times(ctx, 2, 1), i)?, z)?;
        let kept = exp(ctx, ctx.add(x, not_turns)?);
        assert_ne!(kept, exp(ctx, x));
        Ok(())
    })
}
