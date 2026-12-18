use super::*;

#[test]
fn exact_folding_and_principal_roots() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let third = fraction(ctx, 1, 3);
        assert_eq!(ctx.add(third, fraction(ctx, 2, 3))?, integer(ctx, 1));
        assert_eq!(ctx.multiply(third, integer(ctx, -6))?, integer(ctx, -2));
        assert_eq!(
            ctx.power(fraction(ctx, -2, 3), integer(ctx, -3))?,
            fraction(ctx, -27, 8)
        );
        assert_eq!(
            ctx.power(fraction(ctx, 8, 27), fraction(ctx, -2, 3))?,
            fraction(ctx, 9, 4)
        );
        // Exact roots of larger perfect powers fold too.
        assert_eq!(
            ctx.power(integer(ctx, 16), fraction(ctx, 1, 2))?,
            integer(ctx, 4)
        );
        assert_eq!(
            ctx.power(integer(ctx, 16), fraction(ctx, 3, 2))?,
            integer(ctx, 64)
        );
        assert_eq!(
            ctx.power(fraction(ctx, 1_000_000, 729), fraction(ctx, 1, 3))?,
            fraction(ctx, 100, 9)
        );
        let inexact = ctx.power(integer(ctx, 15), fraction(ctx, 1, 2))?;
        assert_eq!(
            arguments(ctx, inexact, BuiltinFunction::Power)[0],
            integer(ctx, 15)
        );
        // The principal cube root of -8 is 2 (-1)^(1/3), not -2.
        let complex = ctx.power(integer(ctx, -8), third)?;
        let minus_one_third = ctx.power(integer(ctx, -1), third)?;
        assert_eq!(complex, ctx.multiply(integer(ctx, 2), minus_one_third)?);
        Ok(())
    });
}

#[test]
fn exact_bit_boundary() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let two = integer(ctx, 2);
        let NodeView::Integer(value) = ctx.view(ctx.power(two, integer(ctx, 9999))?)? else {
            panic!("expected integer")
        };
        assert_eq!(value.bit_length(), 10000);
        for exponent in [10000, i64::MAX, i64::MIN] {
            let index = integer(ctx, exponent);
            assert_eq!(
                arguments(ctx, ctx.power(two, index)?, BuiltinFunction::Power),
                &[two, index]
            );
        }
        Ok(())
    });
}
