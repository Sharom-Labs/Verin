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

fn named(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Facts {
    let function = ctx.registry().function(name).unwrap();
    facts(ctx, ctx.construct(function, arguments).unwrap())
}

fn sign(facts: &Facts) -> i32 {
    if facts.bits.contains(FactBits::POSITIVE) {
        1
    } else if facts.bits.contains(FactBits::NEGATIVE) {
        -1
    } else {
        0
    }
}

#[test]
fn hyperbolic_and_arctan_facts_follow_real_arguments() {
    with_ctx(|ctx| {
        let z = symbol(ctx, "z");
        let p = member(ctx, "p", "PositiveReals");
        let n = negate(ctx, p);
        for name in ["sinh", "tanh", "arctan", "arsinh"] {
            let complex = named(ctx, name, &[z]);
            assert!(
                complex.bits.contains(FactBits::SCALAR) && !real(&complex),
                "{name}"
            );
            let positive = named(ctx, name, &[p]);
            assert!(real(&positive) && sign(&positive) == 1, "{name}");
            // f(-p) is -f(p) by parity, so negative.
            assert_eq!(sign(&named(ctx, name, &[n])), -1, "{name}");
        }
        let cosh = named(ctx, "cosh", &[n]);
        assert!(real(&cosh) && sign(&cosh) == 1);
        assert!(!real(&named(ctx, "cosh", &[z])));
        Ok(())
    })
}

#[test]
fn inverse_functions_are_real_only_inside_their_intervals() {
    with_ctx(|ctx| {
        let third = fraction(ctx, 1, 3);
        let minus_third = fraction(ctx, -1, 3);
        let two = int(ctx, 2);
        assert_eq!(sign(&named(ctx, "arcsin", &[third])), 1);
        assert!(real(&named(ctx, "arcsin", &[third])));
        assert!(!real(&named(ctx, "arcsin", &[two])));
        // arccos(-1/3) = π - arccos(1/3): positive either way.
        let arccos = named(ctx, "arccos", &[third]);
        assert!(real(&arccos) && sign(&arccos) == 1);
        assert!(!real(&named(ctx, "arccos", &[two])));
        assert!(real(&named(ctx, "artanh", &[third])));
        assert_eq!(sign(&named(ctx, "artanh", &[minus_third])), -1);
        assert!(!real(&named(ctx, "artanh", &[two])));
        let arcosh = named(ctx, "arcosh", &[two]);
        assert!(real(&arcosh) && sign(&arcosh) == 1);
        assert!(!real(&named(ctx, "arcosh", &[third])));
        Ok(())
    })
}

#[test]
fn arctan2_is_real_with_the_sign_of_y() {
    with_ctx(|ctx| {
        let z = symbol(ctx, "z");
        let p = member(ctx, "p", "PositiveReals");
        let r = member(ctx, "r", "Reals");
        // Defined only for real arguments, so real wherever defined.
        assert!(real(&named(ctx, "arctan_xy", &[z, z])));
        assert_eq!(sign(&named(ctx, "arctan_xy", &[r, p])), 1);
        assert_eq!(sign(&named(ctx, "arctan_xy", &[r, negate(ctx, p)])), -1);
        assert_eq!(sign(&named(ctx, "arctan_xy", &[r, r])), 0);
        Ok(())
    })
}
