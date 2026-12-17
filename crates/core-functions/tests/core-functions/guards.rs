use super::*;

fn guarded(ctx: &Ctx<'_>, expression: Expr, expected: Expr, base: Expr) {
    let NodeView::Guarded { value, conditions } = ctx.view(expression).unwrap() else {
        panic!("lost condition")
    };
    assert_eq!(value, expected);
    assert_eq!(conditions.len(), 1);
    assert_eq!(
        arguments(ctx, conditions[0], BuiltinFunction::NotEqual),
        &[base, integer(ctx, 0)]
    );
}

#[test]
#[ignore = "needs kernel"]
fn cancelling_negative_exponents_preserves_the_pole() {
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let one = integer(ctx, 1);
        let inverse = ctx.power(x, integer(ctx, -1))?;
        guarded(ctx, ctx.multiply(x, inverse)?, one, x);
        let a = symbol(ctx, "a");
        guarded(
            ctx,
            ctx.multiply(ctx.power(x, a)?, inverse)?,
            ctx.power(x, ctx.add(a, integer(ctx, -1))?)?,
            x,
        );
        guarded(ctx, ctx.power(inverse, integer(ctx, 0))?, one, x);
        guarded(
            ctx,
            ctx.multiply(ctx.power(x, integer(ctx, 2))?, inverse)?,
            x,
            x,
        );
        guarded(ctx, ctx.power(inverse, integer(ctx, -1))?, x, x);
        guarded(
            ctx,
            ctx.multiply(ctx.power(x, fraction(ctx, -1, 2))?, x)?,
            ctx.power(x, fraction(ctx, 1, 2))?,
            x,
        );
        Ok(())
    });
}

#[test]
#[ignore = "needs kernel"]
fn dropping_subtrees_keeps_nested_domains() {
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let one = integer(ctx, 1);
        let zero = integer(ctx, 0);
        let inverse = ctx.power(x, integer(ctx, -1))?;
        guarded(ctx, ctx.multiply(zero, ctx.add(one, inverse)?)?, zero, x);
        guarded(
            ctx,
            ctx.add(inverse, ctx.multiply(integer(ctx, -1), inverse)?)?,
            zero,
            x,
        );
        guarded(ctx, ctx.power(one, inverse)?, one, x);
        let unknown = ctx.power(x, symbol(ctx, "a"))?;
        assert!(
            arguments(ctx, ctx.multiply(zero, unknown)?, BuiltinFunction::Multiply)
                .contains(&unknown)
        );
        Ok(())
    });
}
