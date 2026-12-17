use super::*;

fn sin(ctx: &Ctx<'_>, e: Expr) -> Expr {
    call(ctx, BuiltinFunction::Sin, e).unwrap()
}
fn cos(ctx: &Ctx<'_>, e: Expr) -> Expr {
    call(ctx, BuiltinFunction::Cos, e).unwrap()
}
fn tan(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    call(ctx, BuiltinFunction::Tan, e)
}

/// `coefficient·√radicand`.
fn root(ctx: &Ctx<'_>, numerator: i64, denominator: i64, radicand: i64) -> Expr {
    ctx.multiply(
        fraction(ctx, numerator, denominator),
        sqrt(ctx, int(ctx, radicand)),
    )
    .unwrap()
}

#[test]
fn values_at_zero() {
    with_ctx(|ctx| {
        let zero = int(ctx, 0);
        assert_eq!(sin(ctx, zero), zero);
        assert_eq!(cos(ctx, zero), int(ctx, 1));
        assert_eq!(tan(ctx, zero)?, zero);
        Ok(())
    })
}

#[test]
fn special_angles() {
    with_ctx(|ctx| {
        let half = fraction(ctx, 1, 2);
        assert_eq!(sin(ctx, pi_times(ctx, 1, 6)), half);
        assert_eq!(sin(ctx, pi_times(ctx, 1, 4)), root(ctx, 1, 2, 2));
        assert_eq!(sin(ctx, pi_times(ctx, 1, 3)), root(ctx, 1, 2, 3));
        assert_eq!(sin(ctx, pi_times(ctx, 1, 2)), int(ctx, 1));
        assert_eq!(sin(ctx, pi(ctx)), int(ctx, 0));
        assert_eq!(cos(ctx, pi_times(ctx, 1, 3)), half);
        assert_eq!(cos(ctx, pi_times(ctx, 1, 2)), int(ctx, 0));
        assert_eq!(cos(ctx, pi(ctx)), int(ctx, -1));
        // Supplements and negative angles.
        assert_eq!(sin(ctx, pi_times(ctx, 5, 6)), half);
        assert_eq!(cos(ctx, pi_times(ctx, 2, 3)), fraction(ctx, -1, 2));
        assert_eq!(sin(ctx, pi_times(ctx, -1, 6)), fraction(ctx, -1, 2));
        assert_eq!(cos(ctx, pi_times(ctx, -3, 4)), root(ctx, -1, 2, 2));
        assert_eq!(tan(ctx, pi_times(ctx, 1, 6))?, root(ctx, 1, 3, 3));
        assert_eq!(tan(ctx, pi_times(ctx, 1, 4))?, int(ctx, 1));
        assert_eq!(tan(ctx, pi_times(ctx, -2, 3))?, sqrt(ctx, int(ctx, 3)));
        Ok(())
    })
}

#[test]
fn tangent_poles_are_undefined() {
    with_ctx(|ctx| {
        assert!(is_undefined(tan(ctx, pi_times(ctx, 1, 2))));
        assert!(is_undefined(tan(ctx, pi_times(ctx, -5, 2))));
        Ok(())
    })
}

#[test]
fn whole_periods_reduce() {
    with_ctx(|ctx| {
        // Other multiples of π reduce into (-π, π] (tan: (-π/2, π/2]).
        assert_eq!(
            sin(ctx, pi_times(ctx, 13, 5)),
            sin(ctx, pi_times(ctx, 3, 5))
        );
        assert_eq!(
            cos(ctx, pi_times(ctx, -9, 7)),
            cos(ctx, pi_times(ctx, 5, 7))
        );
        assert_eq!(
            tan(ctx, pi_times(ctx, 6, 5))?,
            tan(ctx, pi_times(ctx, 1, 5))?
        );
        // A kept angle stays as it is.
        let kept = sin(ctx, pi_times(ctx, 2, 5));
        let NodeView::Call { arguments, .. } = ctx.view(kept)? else {
            panic!("kept")
        };
        assert_eq!(arguments, &[pi_times(ctx, 2, 5)]);
        Ok(())
    })
}

#[test]
fn periodicity_with_symbols() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let shifted =
            |numerator, denominator| ctx.add(x, pi_times(ctx, numerator, denominator)).unwrap();
        assert_eq!(sin(ctx, shifted(2, 1)), sin(ctx, x));
        assert_eq!(cos(ctx, shifted(-6, 1)), cos(ctx, x));
        assert_eq!(sin(ctx, shifted(1, 1)), negate(ctx, sin(ctx, x)));
        assert_eq!(cos(ctx, shifted(3, 1)), negate(ctx, cos(ctx, x)));
        assert_eq!(tan(ctx, shifted(1, 1))?, tan(ctx, x)?);
        assert_eq!(sin(ctx, shifted(9, 4)), sin(ctx, shifted(1, 4)));
        // 2πn for an integer n; tan also drops πn.
        let n = member(ctx, "n", "Integers");
        let turns = ctx.multiply(pi_times(ctx, 2, 1), n)?;
        assert_eq!(sin(ctx, ctx.add(x, turns)?), sin(ctx, x));
        let half_turns = ctx.multiply(pi(ctx), n)?;
        assert_eq!(tan(ctx, ctx.add(x, half_turns)?)?, tan(ctx, x)?);
        assert_ne!(sin(ctx, ctx.add(x, half_turns)?), sin(ctx, x));
        Ok(())
    })
}

#[test]
fn parity() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let minus_x = negate(ctx, x);
        assert_eq!(sin(ctx, minus_x), negate(ctx, sin(ctx, x)));
        assert_eq!(cos(ctx, minus_x), cos(ctx, x));
        assert_eq!(tan(ctx, minus_x)?, negate(ctx, tan(ctx, x)?));
        let two = int(ctx, 2);
        assert_eq!(sin(ctx, int(ctx, -2)), negate(ctx, sin(ctx, two)));
        let product = ctx.multiply(fraction(ctx, -3, 2), x)?;
        let positive = ctx.multiply(fraction(ctx, 3, 2), x)?;
        assert_eq!(cos(ctx, product), cos(ctx, positive));
        Ok(())
    })
}
