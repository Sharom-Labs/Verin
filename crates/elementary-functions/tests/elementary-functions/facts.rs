use super::*;

fn facts(ctx: &Ctx<'_>, e: Expr) -> Facts {
    ctx.facts(e).unwrap().into_owned()
}

fn real(facts: &Facts) -> bool {
    facts.domain.standard.contains(StandardDomain::REALS)
}

#[test]
fn exponential_is_nonzero_and_positive_on_reals() {
    with_ctx(|ctx| {
        let z = symbol(ctx, "z");
        let r = member(ctx, "r", "Reals");
        let complex = facts(ctx, call(ctx, BuiltinFunction::Exp, z)?);
        assert!(complex.bits.contains(FactBits::NONZERO));
        assert!(!real(&complex) && !complex.bits.contains(FactBits::POSITIVE));
        let positive = facts(ctx, call(ctx, BuiltinFunction::Exp, r)?);
        assert!(real(&positive) && positive.bits.contains(FactBits::POSITIVE));
        Ok(())
    })
}

#[test]
fn trigonometric_functions_are_real_on_reals() {
    with_ctx(|ctx| {
        let z = symbol(ctx, "z");
        let r = member(ctx, "r", "Reals");
        for function in [
            BuiltinFunction::Sin,
            BuiltinFunction::Cos,
            BuiltinFunction::Tan,
        ] {
            assert!(real(&facts(ctx, call(ctx, function, r)?)));
            let complex = facts(ctx, call(ctx, function, z)?);
            assert!(!real(&complex) && complex.bits.contains(FactBits::SCALAR));
        }
        Ok(())
    })
}

#[test]
fn logarithm_is_real_on_positive_reals() {
    with_ctx(|ctx| {
        let p = member(ctx, "p", "PositiveReals");
        let r = member(ctx, "r", "Reals");
        assert!(real(&facts(ctx, call(ctx, BuiltinFunction::Log, p)?)));
        assert!(!real(&facts(ctx, call(ctx, BuiltinFunction::Log, r)?)));
        let above = facts(ctx, call(ctx, BuiltinFunction::Log, int(ctx, 2))?);
        assert!(above.bits.contains(FactBits::POSITIVE));
        let below = facts(ctx, call(ctx, BuiltinFunction::Log, fraction(ctx, 1, 2))?);
        assert!(below.bits.contains(FactBits::NEGATIVE));
        let negative = facts(ctx, call(ctx, BuiltinFunction::Log, int(ctx, -2))?);
        assert!(!real(&negative));
        Ok(())
    })
}
