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

#[test]
fn integer_coefficients_stay_exact_at_the_word_boundary() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        for (left, right, coefficient) in [
            (3, -7, -21),
            (-1, -1, 1),
            (i64::MAX, 2, 18_446_744_073_709_551_614_i128),
        ] {
            let factors = [integer(ctx, left), x, integer(ctx, right), y];
            let expected = ctx.construct_builtin(
                BuiltinFunction::Multiply,
                &[ctx.integer(Integer::from_i128(coefficient))?, x, y],
            )?;
            assert_eq!(
                ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?,
                expected
            );
        }
        Ok(())
    });
}
