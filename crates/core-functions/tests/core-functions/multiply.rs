use super::*;

#[test]
fn common_principal_base_adds_exponents() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let root = ctx.power(x, fraction(ctx, 1, 2))?;
        assert_eq!(ctx.multiply(root, root)?, x);
        assert_eq!(ctx.multiply(x, x)?, ctx.power(x, integer(ctx, 2))?);
        assert_eq!(
            ctx.multiply(root, ctx.power(x, fraction(ctx, 1, 3))?)?,
            ctx.power(x, fraction(ctx, 5, 6))?
        );
        let a = symbol(ctx, "a");
        let b = symbol(ctx, "b");
        let two = integer(ctx, 2);
        assert_eq!(
            ctx.multiply(ctx.power(two, a)?, ctx.power(two, b)?)?,
            ctx.power(two, ctx.add(a, b)?)?
        );
        let undecided = ctx.multiply(ctx.power(x, a)?, ctx.power(x, b)?)?;
        assert_eq!(
            arguments(ctx, undecided, BuiltinFunction::Multiply).len(),
            2
        );
        Ok(())
    });
}
