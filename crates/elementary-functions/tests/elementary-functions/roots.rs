use super::*;

#[test]
fn square_root_is_the_half_power() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        assert_eq!(sqrt(ctx, x), ctx.power(x, fraction(ctx, 1, 2))?);
        assert_eq!(sqrt(ctx, int(ctx, 4)), int(ctx, 2));
        assert_eq!(sqrt(ctx, int(ctx, -1)), i(ctx));
        // The core rules decide: √(t²) = t only for nonnegative real t.
        let t = member(ctx, "t", "NonnegativeReals");
        assert_eq!(sqrt(ctx, ctx.power(t, int(ctx, 2))?), t);
        let r = member(ctx, "r", "Reals");
        let square = ctx.power(r, int(ctx, 2))?;
        assert_ne!(sqrt(ctx, square), r);
        Ok(())
    })
}
