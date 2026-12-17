use super::*;

#[test]
#[ignore = "needs kernel"]
fn exact_folding_and_principal_roots() {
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
        let complex = ctx.power(integer(ctx, -8), third)?;
        assert_eq!(
            arguments(ctx, complex, BuiltinFunction::Power)[0],
            integer(ctx, -8)
        );
        Ok(())
    });
}

#[test]
#[ignore = "needs kernel"]
fn exact_bit_boundary() {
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
