use super::*;

#[test]
fn imaginary_unit_is_the_principal_square_root_of_minus_one() {
    with_ctx(|ctx| {
        let half = fraction(ctx, 1, 2);
        assert_eq!(i(ctx), ctx.power(int(ctx, -1), half)?);
        // Core arithmetic then knows i² = -1.
        assert_eq!(ctx.multiply(i(ctx), i(ctx))?, int(ctx, -1));
        Ok(())
    })
}

#[test]
fn pi_and_e_are_positive_reals() {
    with_ctx(|ctx| {
        for name in ["pi", "E"] {
            let facts = ctx.facts(constant(ctx, name))?;
            assert!(facts.domain.standard.contains(StandardDomain::REALS));
            assert!(facts.bits.contains(FactBits::POSITIVE));
            assert!(facts.bits.contains(FactBits::NONZERO));
        }
        // So core arithmetic may merge their powers (π² · π⁻¹ = π). It
        // keeps π⁰ for now: its erasure check vetoes every foreign call.
        let pi = pi(ctx);
        let square = ctx.power(pi, int(ctx, 2))?;
        assert_eq!(ctx.multiply(square, ctx.power(pi, int(ctx, -1))?)?, pi);
        Ok(())
    })
}

#[test]
fn constants_are_found_by_exact_name_only() {
    with_ctx(|ctx| {
        let registry = ctx.registry();
        for name in ["pi", "E", "I", "exp", "log", "sin", "cos", "tan", "sqrt"] {
            assert!(registry.function(name).is_some(), "{name}");
        }
        for name in ["Pi", "e", "i", "ln", "Sqrt"] {
            assert!(registry.function(name).is_none(), "{name}");
        }
        assert!(
            registry
                .suggest_function("sine")
                .contains(&"sin".to_string())
        );
        Ok(())
    })
}
