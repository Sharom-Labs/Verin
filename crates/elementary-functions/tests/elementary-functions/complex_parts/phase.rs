use super::*;

#[test]
fn exact_values() {
    with_ctx(|ctx| {
        assert_eq!(phase(ctx, int(ctx, 3)), int(ctx, 0));
        assert_eq!(phase(ctx, int(ctx, -3)), pi(ctx));
        assert_eq!(phase(ctx, i(ctx)), pi_times(ctx, 1, 2));
        assert_eq!(phase(ctx, negate(ctx, i(ctx))), pi_times(ctx, -1, 2));
        let root = ctx.power(int(ctx, -1), fraction(ctx, 1, 3))?;
        assert_eq!(phase(ctx, root), pi_times(ctx, 1, 3));
        assert_eq!(phase(ctx, negate(ctx, root)), pi_times(ctx, -2, 3));
        assert!(is_undefined(apply(ctx, "phase", int(ctx, 0))));
        Ok(())
    })
}

#[test]
fn positive_factors_drop() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let p = member(ctx, "p", "PositiveReals");
        assert_eq!(phase(ctx, ctx.multiply(p, x)?), phase(ctx, x));
        Ok(())
    })
}

#[test]
fn gaussian_rationals_through_arctan_xy() {
    with_ctx(|ctx| {
        assert_eq!(phase(ctx, gaussian(ctx, 1, 1)), pi_times(ctx, 1, 4));
        assert_eq!(phase(ctx, gaussian(ctx, -1, 1)), pi_times(ctx, 3, 4));
        assert_eq!(phase(ctx, gaussian(ctx, -1, -1)), pi_times(ctx, -3, 4));
        assert_eq!(
            line(ctx, phase(ctx, gaussian(ctx, 3, 4))),
            "arctan(x=3, y=4)"
        );
        assert_eq!(
            line(ctx, phase(ctx, gaussian(ctx, -3, -4))),
            "arctan(x=-3, y=-4)"
        );
        Ok(())
    })
}
