use super::*;

#[test]
fn numbers_facts_and_gaussian_rationals() {
    with_ctx(|ctx| {
        assert_eq!(sign(ctx, int(ctx, -7)), int(ctx, -1));
        assert_eq!(sign(ctx, int(ctx, 0)), int(ctx, 0));
        assert_eq!(sign(ctx, pi(ctx)), int(ctx, 1));
        let n = member(ctx, "n", "NegativeReals");
        assert_eq!(sign(ctx, n), int(ctx, -1));
        // sign(3 + 4ⅈ) = 3/5 + 4/5·ⅈ.
        let expected = ctx.add(
            fraction(ctx, 3, 5),
            ctx.multiply(fraction(ctx, 4, 5), i(ctx))?,
        )?;
        assert_eq!(sign(ctx, gaussian(ctx, 3, 4)), expected);
        assert_eq!(sign(ctx, i(ctx)), i(ctx));
        Ok(())
    })
}

#[test]
fn products_and_oddness() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        assert_eq!(sign(ctx, ctx.multiply(int(ctx, 2), x)?), sign(ctx, x));
        assert_eq!(sign(ctx, negate(ctx, x)), negate(ctx, sign(ctx, x)));
        let difference = ctx.add(x, negate(ctx, y))?;
        let reversed = ctx.add(y, negate(ctx, x))?;
        assert_eq!(sign(ctx, reversed), negate(ctx, sign(ctx, difference)));
        assert_eq!(sign(ctx, sign(ctx, x)), sign(ctx, x));
        let r = member(ctx, "r", "Reals");
        let facts = ctx.facts(sign(ctx, r))?;
        assert!(facts.domain.standard.contains(StandardDomain::INTEGERS));
        Ok(())
    })
}
