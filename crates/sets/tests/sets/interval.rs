use cedar_kernel::*;

use crate::support::*;

#[test]
fn a_positive_start_makes_members_positive_reals() {
    with_ctx(|ctx| {
        let domain = interval(ctx, int(ctx, 1), int(ctx, 2), false, false)?;
        let t = member(ctx, "t", domain)?;
        assert!(has(
            ctx,
            t,
            FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE
        ));
        assert!(in_set(
            ctx,
            t,
            StandardDomain::REALS | StandardDomain::COMPLEXES
        ));
        assert!(!in_set(ctx, t, StandardDomain::INTEGERS));
        Ok(())
    });
}

#[test]
fn an_excluded_zero_start_makes_members_positive() {
    with_ctx(|ctx| {
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        let closed = member(ctx, "a", interval(ctx, zero, one, false, false)?)?;
        assert!(has(ctx, closed, FactBits::NONNEGATIVE));
        assert!(!has(ctx, closed, FactBits::NONZERO));
        let open = member(ctx, "b", interval(ctx, zero, one, true, false)?)?;
        assert!(has(ctx, open, FactBits::POSITIVE | FactBits::NONZERO));
        Ok(())
    });
}

#[test]
fn ends_bound_members_from_above() {
    with_ctx(|ctx| {
        let (minus_two, zero) = (int(ctx, -2), int(ctx, 0));
        let closed = member(ctx, "a", interval(ctx, minus_two, zero, false, false)?)?;
        assert!(has(ctx, closed, FactBits::NONPOSITIVE));
        assert!(!has(ctx, closed, FactBits::NEGATIVE));
        let open = member(ctx, "b", interval(ctx, minus_two, zero, false, true)?)?;
        assert!(has(ctx, open, FactBits::NEGATIVE | FactBits::NONZERO));
        // An interval around zero gives no sign.
        let around = member(ctx, "c", interval(ctx, minus_two, int(ctx, 2), true, true)?)?;
        assert!(in_set(ctx, around, StandardDomain::REALS));
        assert!(
            !has(ctx, around, FactBits::NONNEGATIVE) && !has(ctx, around, FactBits::NONPOSITIVE)
        );
        Ok(())
    });
}

#[test]
fn endpoints_not_proved_real_claim_nothing() {
    with_ctx(|ctx| {
        let z = ctx.symbol("z", SymbolOptions::default())?;
        let t = member(ctx, "t", interval(ctx, int(ctx, 1), z, false, false)?)?;
        assert!(!in_set(ctx, t, StandardDomain::REALS));
        assert!(!has(ctx, t, FactBits::POSITIVE));
        Ok(())
    });
}

#[test]
fn finite_endpoints_not_proved_real_make_members_finite() {
    with_ctx(|ctx| {
        let z = ctx.symbol("z", SymbolOptions::default())?;
        let t = member(ctx, "t", interval(ctx, int(ctx, 1), z, false, false)?)?;
        assert!(ctx.facts(t)?.is_finite_scalar());
        // An endpoint that may be infinite bounds nothing.
        let extended = member(ctx, "e", set(ctx, "ExtendedReals"))?;
        let u = member(
            ctx,
            "u",
            interval(ctx, int(ctx, 1), extended, false, false)?,
        )?;
        assert!(!ctx.facts(u)?.is_finite_scalar());
        Ok(())
    });
}

#[test]
fn end_flags_must_be_true_or_false() {
    with_ctx(|ctx| {
        let function = ctx.registry().function("Interval").unwrap();
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        let error = ctx
            .construct(function, &[zero, one, one, flag(ctx, false)])
            .unwrap_err();
        assert!(
            matches!(error.kind, ErrorKind::InvalidArgument { parameter } if parameter == "left_open")
        );
        Ok(())
    });
}

#[test]
fn infinite_ends_bound_nothing() {
    with_ctx(|ctx| {
        let infinity = ctx.construct_builtin(BuiltinFunction::Infinity, &[])?;
        let negative = ctx.construct_builtin(BuiltinFunction::NegativeInfinity, &[])?;
        let zero = int(ctx, 0);
        // (0, ∞) is the positive reals.
        let open = member(ctx, "p", interval(ctx, zero, infinity, true, true)?)?;
        assert!(has(ctx, open, FactBits::POSITIVE));
        assert!(in_set(ctx, open, StandardDomain::REALS));
        // (-∞, ∞) is the reals, with no sign.
        let all = member(ctx, "r", interval(ctx, negative, infinity, true, true)?)?;
        assert!(in_set(ctx, all, StandardDomain::REALS));
        assert!(!has(
            ctx,
            all,
            FactBits::NONNEGATIVE | FactBits::NONPOSITIVE
        ));
        // [0, ∞] holds ∞ itself: an extended real, not a real.
        let closed = member(ctx, "e", interval(ctx, zero, infinity, false, false)?)?;
        assert!(in_set(ctx, closed, StandardDomain::EXTENDED_REALS));
        assert!(!in_set(ctx, closed, StandardDomain::REALS));
        assert!(has(ctx, closed, FactBits::NONNEGATIVE));
        Ok(())
    });
}
