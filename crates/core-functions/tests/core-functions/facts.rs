use super::*;

#[test]
fn order_facts_do_not_leak_to_complex_squares() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let two = integer(ctx, 2);
        let half = fraction(ctx, 1, 2);
        let x = symbol(ctx, "x");
        let square = ctx.facts(ctx.power(x, two)?)?;
        assert!(square.domain.standard.contains(StandardDomain::COMPLEXES));
        assert!(!square.domain.standard.contains(StandardDomain::REALS));
        assert!(
            !square
                .bits
                .contains(FactBits::NONNEGATIVE | FactBits::NONZERO)
        );
        let root = ctx.power(two, half)?;
        let negative = ctx.multiply(integer(ctx, -1), root)?;
        assert!(ctx.facts(negative)?.bits.contains(FactBits::NEGATIVE));
        let sum = ctx.add(negative, integer(ctx, -3))?;
        let facts = ctx.facts(sum)?;
        assert!(facts.domain.standard.contains(StandardDomain::REALS));
        assert!(facts.bits.contains(FactBits::NEGATIVE));
        assert!(
            ctx.facts(ctx.power(sum, two)?)?
                .bits
                .contains(FactBits::POSITIVE)
        );
        assert!(
            !ctx.facts(ctx.power(sum, half)?)?
                .domain
                .standard
                .contains(StandardDomain::REALS)
        );
        assert!(
            !ctx.facts(ctx.add(root, integer(ctx, -1))?)?
                .bits
                .contains(FactBits::NEGATIVE)
        );
        Ok(())
    });
}
