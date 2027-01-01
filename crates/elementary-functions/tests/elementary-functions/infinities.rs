//! Elementary functions at infinite arguments: limits along the real axis,
//! `Undefined` where there is none, kept otherwise.

use super::*;

#[test]
fn limits_along_the_real_axis() {
    with_ctx(|ctx| {
        for (input, expected) in [
            ("exp(∞)", "∞"),
            ("exp(-∞)", "0"),
            ("log(∞)", "∞"),
            ("arctan(∞)", "π/2"),
            ("arctan(-∞)", "-π/2"),
            ("tanh(∞)", "1"),
            ("tanh(-∞)", "-1"),
            ("sinh(-∞)", "-∞"),
            ("cosh(-∞)", "∞"),
            ("coth(∞)", "1"),
            ("coth(-∞)", "-1"),
            ("sech(-∞)", "0"),
            ("csch(∞)", "0"),
            ("abs(-∞)", "∞"),
            ("sqrt(∞)", "∞"),
            ("exp(-x·∞)", "exp(x·(-∞))"),
            ("log(-∞)", "log(-∞)"),
            ("arcsin(∞)", "arcsin(∞)"),
        ] {
            assert_eq!(line(ctx, parse(ctx, input)), expected, "{input}");
        }
        Ok(())
    })
}

#[test]
fn no_limit_is_undefined() {
    with_ctx(|ctx| {
        let infinity = ctx.construct_builtin(BuiltinFunction::Infinity, &[])?;
        let complex = ctx.construct_builtin(BuiltinFunction::ComplexInfinity, &[])?;
        for function in [
            BuiltinFunction::Sin,
            BuiltinFunction::Cos,
            BuiltinFunction::Tan,
        ] {
            assert!(is_undefined(call(ctx, function, infinity)));
            assert!(is_undefined(call(ctx, function, complex)));
        }
        assert!(is_undefined(call(ctx, BuiltinFunction::Exp, complex)));
        Ok(())
    })
}

#[test]
fn kept_calls_claim_no_finite_domain() {
    with_ctx(|ctx| {
        let kept = parse(ctx, "log(-∞)");
        let facts = ctx.facts(kept)?;
        assert!(!facts.domain.standard.contains(StandardDomain::COMPLEXES));
        assert!(facts.bits.contains(FactBits::HAS_INFINITY));
        Ok(())
    })
}
