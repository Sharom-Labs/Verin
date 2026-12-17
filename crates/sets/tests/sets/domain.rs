use cedar_kernel::*;

use crate::support::*;

#[test]
fn a_domain_that_is_not_a_set_is_rejected() {
    with_ctx(|ctx| {
        let x = ctx.symbol("x", SymbolOptions::default())?;
        for domain in [int(ctx, 3), x, ctx.add(x, int(ctx, 1))?] {
            let error = member(ctx, "t", domain).unwrap_err();
            assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        }
        Ok(())
    });
}

#[test]
fn the_declared_set_is_kept_with_its_facts() {
    with_ctx(|ctx| {
        let reals = set(ctx, "Reals");
        let x = member(ctx, "x", reals)?;
        assert_eq!(ctx.facts(x)?.domain.custom, Some(reals));
        assert_eq!(
            ctx.domain_facts(reals)?.map(|facts| facts.domain.standard),
            Some(ctx.facts(x)?.domain.standard)
        );
        Ok(())
    });
}

#[test]
fn construction_rules_read_declared_domains() {
    with_ctx(|ctx| {
        // sqrt(t**2) is t for a positive t declared up front.
        let t = member(ctx, "t", set(ctx, "PositiveReals"))?;
        let half = ctx.rational(Rational::new(
            Integer::ONE,
            Integer::from_i64(2),
            ctx.run(),
        )?)?;
        let root = ctx.power(ctx.power(t, int(ctx, 2))?, half)?;
        assert_eq!(root, t);
        // x/x is 1 for a nonzero x, with no guard left.
        let x = member(ctx, "x", set(ctx, "NegativeReals"))?;
        let quotient = ctx.multiply(x, ctx.power(x, int(ctx, -1))?)?;
        assert_eq!(quotient, int(ctx, 1));
        // A real t is not enough for sqrt(t**2) = t.
        let r = member(ctx, "r", set(ctx, "Reals"))?;
        let square = ctx.power(r, int(ctx, 2))?;
        assert_ne!(ctx.power(square, half)?, r);
        Ok(())
    });
}

#[test]
fn symbols_defined_under_assumed_facts_store_only_their_domain() {
    with_ctx(|ctx| {
        let a = member(ctx, "a", set(ctx, "Reals"))?;
        let positive = Facts {
            bits: FactBits(FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE),
            ..Facts::default()
        };
        let domain = interval(ctx, a, ctx.add(a, int(ctx, 1))?, false, false)?;
        let t = ctx.with_assumed_facts(&[(a, positive)], |ctx| member(ctx, "t", domain))?;
        // a > 0 held only in the scope; t's domain alone does not make it positive.
        assert!(in_set(ctx, t, StandardDomain::REALS));
        assert!(!has(ctx, t, FactBits::POSITIVE));
        Ok(())
    });
}
