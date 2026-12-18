use super::*;

#[test]
fn like_products_share_a_rational_coefficient() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let first = ctx.multiply(fraction(ctx, 3, 4), ctx.multiply(x, y)?)?;
        let second = ctx.multiply(ctx.multiply(y, x)?, fraction(ctx, -1, 3))?;
        assert_eq!(
            ctx.add(first, second)?,
            ctx.multiply(fraction(ctx, 5, 12), ctx.multiply(x, y)?)?
        );
        assert_eq!(
            ctx.add(x, ctx.multiply(integer(ctx, -1), x)?)?,
            integer(ctx, 0)
        );
        Ok(())
    });
}

#[test]
fn held_term_does_not_join_unheld_terms() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let held = ctx.construct_builtin(BuiltinFunction::Hold, &[x])?;
        let sum = ctx.construct_builtin(BuiltinFunction::Add, &[x, held, x])?;
        let terms = arguments(ctx, sum, BuiltinFunction::Add);
        assert_eq!(terms.len(), 2);
        assert!(terms.contains(&held) && terms.contains(&ctx.multiply(integer(ctx, 2), x)?));
        Ok(())
    });
}
