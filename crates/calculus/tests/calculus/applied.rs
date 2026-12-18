//! Derivatives through undefined functions: the chain rule with
//! `derivative_of` heads, and derivatives with respect to calls.

use crate::engine::*;

use crate::support::*;

#[test]
fn the_chain_rule_goes_through_undefined_functions() {
    with_ctx(|ctx| {
        function(ctx, "q", Some(1), "ℂ");
        function(ctx, "f", Some(2), "ℂ");
        let cases = [
            ("q(t)", "q′(t)"),
            ("q(t)**2", "2·q(t)·q′(t)"),
            ("sin(q(t))", "cos(q(t))·q′(t)"),
            ("q(t**2)", "2·t·q′(t²)"),
            ("f(t, t**2)", "2·t·∂₂f(t, t²) + ∂₁f(t, t²)"),
            ("f(x, t)", "∂₂f(x, t)"),
        ];
        for (input, expected) in cases {
            let e = parse(ctx, input);
            assert_eq!(
                text(ctx, derivative_of(ctx, e, "t", 1)?),
                expected,
                "{input}"
            );
        }
        Ok(())
    });
}

#[test]
fn higher_orders_stack_and_mixed_partials_commute() {
    with_ctx(|ctx| {
        function(ctx, "q", Some(1), "ℂ");
        function(ctx, "f", Some(2), "ℂ");
        let q = parse(ctx, "q(t)");
        assert_eq!(text(ctx, derivative_of(ctx, q, "t", 2)?), "q″(t)");
        assert_eq!(text(ctx, derivative_of(ctx, q, "t", 5)?), "q′′′′′(t)");
        let f = parse(ctx, "f(x, y)");
        let xy = derivative_of(ctx, derivative_of(ctx, f, "x", 1)?, "y", 1)?;
        let yx = derivative_of(ctx, derivative_of(ctx, f, "y", 1)?, "x", 1)?;
        assert_eq!(xy, yx);
        assert_eq!(text(ctx, xy), "∂₂∂₁f(x, y)");
        Ok(())
    });
}

#[test]
fn derivatives_with_respect_to_calls_treat_them_as_variables() {
    with_ctx(|ctx| {
        function(ctx, "q", Some(1), "ℂ");
        let cases = [
            ("q(t)**2 + t", "q(t)", "2·q(t)"),
            ("q(t)*q′(t)", "q′(t)", "q(t)"),
            ("q′(t)", "q(t)", "0"),
            ("q(q(t))", "q(t)", "q′(q(t))"),
            ("t*q(t)", "t", "t·q′(t) + q(t)"),
        ];
        for (input, variable, expected) in cases {
            let e = parse(ctx, input);
            let result = derivative_of(ctx, e, variable, 1)?;
            assert_eq!(text(ctx, result), expected, "{input} by {variable}");
        }
        Ok(())
    });
}

#[test]
fn jacobians_with_respect_to_calls() {
    with_ctx(|ctx| {
        function(ctx, "q", Some(1), "ℂ");
        function(ctx, "u", Some(1), "ℂ");
        let v = matrix(ctx, &[&["sin(q(t))*u(t)**2"], &["q(t) + t"]]);
        let result = jacobian(ctx, v, &["q(t)", "u(t)", "t"])?;
        assert_eq!(
            text(ctx, result),
            "matrix((cos(q(t))·u(t)², 2·sin(q(t))·u(t), 2·sin(q(t))·u(t)·u′(t) + cos(q(t))·u(t)²·q′(t)), (1, 0, q′(t) + 1))"
        );
        Ok(())
    });
}

#[test]
fn functions_themselves_are_not_variables() {
    with_ctx(|ctx| {
        function(ctx, "q", Some(1), "ℂ");
        let e = parse(ctx, "q(t)");
        let error = derivative_of(ctx, e, "q", 1).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        let error = derivative_of(ctx, e, "sin(t)", 1).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}

#[test]
fn derivatives_of_real_functions_are_real() {
    with_ctx(|ctx| {
        function(ctx, "q", Some(1), "ℝ");
        let e = derivative_of(ctx, parse(ctx, "q(t)"), "t", 1)?;
        assert!(
            ctx.facts(e)?
                .domain
                .standard
                .contains(StandardDomain::REALS)
        );
        let complex = function(ctx, "p", None, "ℂ");
        let t = parse(ctx, "t");
        let e = derivative_of(ctx, ctx.apply(complex, &[t])?, "t", 1)?;
        let standard = ctx.facts(e)?.domain.standard;
        assert!(standard.contains(StandardDomain::COMPLEXES));
        assert!(!standard.contains(StandardDomain::REALS));
        Ok(())
    });
}

#[test]
fn derivatives_of_extended_functions_stay_extended() {
    with_ctx(|ctx| {
        // Values that may be ±∞ are not narrowed to the reals.
        let q = function(ctx, "q", Some(1), "ExtendedReals");
        let derivative_of = ctx.registry().function("derivative_of").unwrap();
        let first = ctx.construct(derivative_of, &[q, ctx.integer(Integer::from_i64(1))?])?;
        let e = ctx.apply(first, &[parse(ctx, "t")])?;
        let facts = ctx.facts(e)?;
        assert!(
            facts
                .domain
                .standard
                .contains(StandardDomain::EXTENDED_REALS)
        );
        assert!(!facts.is_finite_scalar());
        Ok(())
    });
}

#[test]
fn values_that_may_be_infinite_are_not_differentiated() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "ExtendedReals")]);
        function(ctx, "f", Some(1), "ExtendedReals");
        for (input, variable) in [("x - x", "x"), ("x*y", "y"), ("f(y) - f(y)", "y")] {
            let error = derivative_of(ctx, parse(ctx, input), variable, 1).unwrap_err();
            assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        }
        Ok(())
    });
}

#[test]
fn positions_beyond_a_declared_arity_raise() {
    with_ctx(|ctx| {
        let q = function(ctx, "q", Some(1), "ℂ");
        let derivative_of = ctx.registry().function("derivative_of").unwrap();
        for position in [0, 2] {
            let position = ctx.integer(Integer::from_i64(position))?;
            let error = ctx.construct(derivative_of, &[q, position]).unwrap_err();
            assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        }
        Ok(())
    });
}

#[test]
fn calls_and_their_derivatives_are_substituted_whole() {
    with_ctx(|ctx| {
        function(ctx, "q", Some(1), "ℂ");
        function(ctx, "u", Some(1), "ℂ");
        let e = derivative_of(ctx, parse(ctx, "q(t)**2"), "t", 1)?;
        let pairs = [
            (parse(ctx, "q′(t)"), parse(ctx, "u(t)")),
            (parse(ctx, "q(t)"), parse(ctx, "x")),
        ];
        let replaced = ctx.substitute(e, &pairs, SubstituteOptions::default())?;
        assert_eq!(text(ctx, replaced), "2·x·u(t)");
        // `q(t)` is not part of `q′(t)`.
        let only_call = ctx.substitute(e, &pairs[1..], SubstituteOptions::default())?;
        assert_eq!(text(ctx, only_call), "2·x·q′(t)");
        Ok(())
    });
}
