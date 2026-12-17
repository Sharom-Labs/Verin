use super::*;

#[test]
fn reals_and_gaussian_rationals() {
    with_ctx(|ctx| {
        assert_eq!(conjugate(ctx, pi(ctx)), pi(ctx));
        assert_eq!(conjugate(ctx, int(ctx, -3)), int(ctx, -3));
        let r = member(ctx, "r", "Reals");
        assert_eq!(conjugate(ctx, r), r);
        assert_eq!(conjugate(ctx, gaussian(ctx, 3, 4)), gaussian(ctx, 3, -4));
        assert_eq!(conjugate(ctx, i(ctx)), negate(ctx, i(ctx)));
        Ok(())
    })
}

#[test]
fn pushed_inward() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let sum = ctx.add(x, ctx.multiply(i(ctx), y)?)?;
        let expected = ctx.add(
            conjugate(ctx, x),
            ctx.multiply(negate(ctx, i(ctx)), conjugate(ctx, y))?,
        )?;
        assert_eq!(conjugate(ctx, sum), expected);
        let square = ctx.power(x, int(ctx, 2))?;
        assert_eq!(
            conjugate(ctx, square),
            ctx.power(conjugate(ctx, x), int(ctx, 2))?
        );
        let exponential = call(ctx, BuiltinFunction::Exp, x)?;
        let inside = call(ctx, BuiltinFunction::Exp, conjugate(ctx, x))?;
        assert_eq!(conjugate(ctx, exponential), inside);
        assert_eq!(conjugate(ctx, conjugate(ctx, x)), x);
        // (-1)^(1/3) conjugates to (-1)^(-1/3) = -(-1)^(2/3).
        let root = ctx.power(int(ctx, -1), fraction(ctx, 1, 3))?;
        let expected = negate(ctx, ctx.power(int(ctx, -1), fraction(ctx, 2, 3))?);
        assert_eq!(conjugate(ctx, root), expected);
        Ok(())
    })
}

#[test]
fn branch_cuts_keep_the_call() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let logarithm = call(ctx, BuiltinFunction::Log, x)?;
        assert!(is_call(ctx, conjugate(ctx, logarithm), "conjugate"));
        let root = sqrt(ctx, x);
        assert!(is_call(ctx, conjugate(ctx, root), "conjugate"));
        Ok(())
    })
}
