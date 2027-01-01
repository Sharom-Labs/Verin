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

/// The closed forms for finite arguments are undefined products at infinity,
/// where the functions themselves have limits.
#[test]
fn closed_forms_do_not_make_infinite_arguments_undefined() {
    with_ctx(|ctx| {
        let infinity = ctx.construct_builtin(BuiltinFunction::Infinity, &[])?;
        let negative = ctx.construct_builtin(BuiltinFunction::NegativeInfinity, &[])?;
        for (name, argument, parameter) in [
            ("bessel_first_kind", infinity, fraction(ctx, 1, 2)),
            ("bessel_second_kind", infinity, fraction(ctx, 1, 2)),
            ("modified_bessel_first_kind", infinity, fraction(ctx, 1, 2)),
            ("polylog", negative, int(ctx, 0)),
            ("polylog", negative, int(ctx, -2)),
        ] {
            let function = ctx.registry().function(name).unwrap();
            let kept = ctx.construct(function, &[argument, parameter])?;
            assert!(
                matches!(ctx.view(kept)?, NodeView::Call { function: f, .. } if f == function),
                "{name}"
            );
        }
        Ok(())
    })
}
