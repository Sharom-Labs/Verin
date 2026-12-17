use super::*;

#[test]
fn reals_and_gaussian_rationals() {
    with_ctx(|ctx| {
        let r = member(ctx, "r", "Reals");
        assert_eq!(real_part(ctx, r), r);
        assert_eq!(imaginary_part(ctx, r), int(ctx, 0));
        assert_eq!(real_part(ctx, gaussian(ctx, 3, -4)), int(ctx, 3));
        assert_eq!(imaginary_part(ctx, gaussian(ctx, 3, -4)), int(ctx, -4));
        assert_eq!(imaginary_part(ctx, i(ctx)), int(ctx, 1));
        Ok(())
    })
}

#[test]
fn imaginary_part_of_a_real_keeps_definedness() {
    with_ctx(|ctx| {
        let h = member(ctx, "h", "Reals");
        let reciprocal = ctx.power(h, int(ctx, -1))?;
        let expected = guarded(ctx, int(ctx, 0), &[not_equal_zero(ctx, h)]);
        assert_eq!(imaginary_part(ctx, reciprocal), expected);
        Ok(())
    })
}

#[test]
fn linear_over_the_reals() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let r = member(ctx, "r", "Reals");
        // re(x + ⅈ·y) = re(x) - im(y); im(x + ⅈ·y) = im(x) + re(y).
        let sum = ctx.add(x, ctx.multiply(i(ctx), y)?)?;
        let real = ctx.add(real_part(ctx, x), negate(ctx, imaginary_part(ctx, y)))?;
        let imaginary = ctx.add(imaginary_part(ctx, x), real_part(ctx, y))?;
        assert_eq!(real_part(ctx, sum), real);
        assert_eq!(imaginary_part(ctx, sum), imaginary);
        // Real factors come out.
        let scaled = ctx.multiply(ctx.multiply(int(ctx, 2), r)?, x)?;
        let expected = ctx.multiply(ctx.multiply(int(ctx, 2), r)?, real_part(ctx, x))?;
        assert_eq!(real_part(ctx, scaled), expected);
        // Products of complex values stay.
        assert!(is_call(
            ctx,
            real_part(ctx, ctx.multiply(x, y)?),
            "real_part"
        ));
        assert_eq!(real_part(ctx, conjugate(ctx, x)), real_part(ctx, x));
        assert_eq!(
            imaginary_part(ctx, conjugate(ctx, x)),
            negate(ctx, imaginary_part(ctx, x))
        );
        Ok(())
    })
}
