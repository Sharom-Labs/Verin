use super::*;

fn bits(ctx: &Ctx<'_>, e: Expr) -> FactBits {
    ctx.facts(e).unwrap().bits
}

fn is_real(ctx: &Ctx<'_>, e: Expr) -> bool {
    ctx.facts(e)
        .unwrap()
        .domain
        .standard
        .contains(StandardDomain::REALS)
}

#[test]
fn components_are_real() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let magnitude = abs(ctx, x);
        assert!(is_real(ctx, magnitude));
        assert!(bits(ctx, magnitude).contains(FactBits::NONNEGATIVE));
        assert!(!bits(ctx, magnitude).contains(FactBits::POSITIVE));
        for e in [real_part(ctx, x), imaginary_part(ctx, x), phase(ctx, x)] {
            assert!(is_real(ctx, e));
        }
        assert!(!is_real(ctx, conjugate(ctx, x)));
        assert!(!is_real(ctx, sign(ctx, x)));
        Ok(())
    })
}

#[test]
fn magnitude_is_zero_exactly_at_zero() {
    with_ctx(|ctx| {
        let exponential = call(ctx, BuiltinFunction::Exp, symbol(ctx, "x"))?;
        let magnitude = abs(ctx, ctx.add(exponential, i(ctx))?);
        assert!(bits(ctx, magnitude).contains(FactBits::NONNEGATIVE));
        // |exp x| is exp(re x), positive.
        let positive = abs(ctx, exponential);
        assert!(bits(ctx, positive).contains(FactBits::POSITIVE));
        // The sign of the magnitude reads the facts: sign(|x|) stays (x may be 0).
        let x = symbol(ctx, "x");
        assert!(is_call(ctx, sign(ctx, abs(ctx, x)), "sign"));
        assert_eq!(sign(ctx, abs(ctx, exponential)), int(ctx, 1));
        Ok(())
    })
}
