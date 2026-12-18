//! Nonpositive real bases: `(-y)^a = y^a (-1)^a` for real `y ≥ 0` and a
//! nonintegral rational `a`, and towers over a reduced power of -1.
use super::*;

fn minus_one_power(ctx: &Ctx<'_>, top: i64, bottom: i64) -> Expr {
    ctx.power(integer(ctx, -1), fraction(ctx, top, bottom))
        .unwrap()
}

fn power(ctx: &Ctx<'_>, base: Expr, top: i64, bottom: i64) -> Expr {
    ctx.power(base, fraction(ctx, top, bottom)).unwrap()
}

fn times(ctx: &Ctx<'_>, factors: &[Expr]) -> Expr {
    ctx.construct_builtin(BuiltinFunction::Multiply, factors)
        .unwrap()
}

#[test]
fn negative_rational_bases_split_off_a_power_of_minus_one() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let i = minus_one_power(ctx, 1, 2);
        let minus_four = integer(ctx, -4);
        assert_eq!(
            power(ctx, minus_four, 1, 2),
            times(ctx, &[integer(ctx, 2), i])
        );
        assert_eq!(
            power(ctx, integer(ctx, -8), 1, 3),
            times(ctx, &[integer(ctx, 2), minus_one_power(ctx, 1, 3)])
        );
        let root_two = power(ctx, integer(ctx, 2), 1, 2);
        let split = power(ctx, integer(ctx, -2), 1, 2);
        assert_eq!(split, times(ctx, &[root_two, i]));
        assert_eq!(arguments(ctx, split, BuiltinFunction::Multiply).len(), 2);
        // (-4)^(3/2) = 8 (-1)^(3/2) = -8 I.
        assert_eq!(
            power(ctx, minus_four, 3, 2),
            times(ctx, &[integer(ctx, -8), i])
        );
        assert_eq!(
            power(ctx, fraction(ctx, -1, 4), 1, 2),
            times(ctx, &[fraction(ctx, 1, 2), i])
        );
        // 8^(-1/3) (-1)^(-1/3) = (1/2)(-(-1)^(2/3)).
        assert_eq!(
            power(ctx, integer(ctx, -8), -1, 3),
            times(ctx, &[fraction(ctx, -1, 2), minus_one_power(ctx, 2, 3)])
        );
        // The positive part takes the canonical radical form: 2·3^(1/2)·I.
        let root_three = power(ctx, integer(ctx, 3), 1, 2);
        assert_eq!(
            power(ctx, integer(ctx, -12), 1, 2),
            times(ctx, &[integer(ctx, 2), root_three, i])
        );
        // Integer exponents still fold to rationals.
        assert_eq!(
            ctx.power(integer(ctx, -2), integer(ctx, 3))?,
            integer(ctx, -8)
        );
        Ok(())
    });
}

#[test]
fn nonpositive_bases_by_facts_split_too() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let i = minus_one_power(ctx, 1, 2);
        // -√2 - 3 is a negative real by facts.
        let root_two = power(ctx, integer(ctx, 2), 1, 2);
        let positive = ctx.add(root_two, integer(ctx, 3))?;
        let negative = ctx.multiply(integer(ctx, -1), positive)?;
        assert_eq!(
            power(ctx, negative, 1, 2),
            times(ctx, &[power(ctx, positive, 1, 2), i])
        );
        assert_eq!(
            power(ctx, negative, 1, 3),
            times(
                ctx,
                &[power(ctx, positive, 1, 3), minus_one_power(ctx, 1, 3)]
            )
        );
        // -√2: the positive part is a tower with a real inner exponent.
        let minus_root = ctx.multiply(integer(ctx, -1), root_two)?;
        assert_eq!(
            power(ctx, minus_root, 1, 2),
            times(ctx, &[power(ctx, integer(ctx, 2), 1, 4), i])
        );
        // A complex symbol is kept: (-x)^(1/2) is not x^(1/2) I in general.
        let x = symbol(ctx, "x");
        let minus_x = ctx.multiply(integer(ctx, -1), x)?;
        let kept = power(ctx, minus_x, 1, 2);
        assert_eq!(arguments(ctx, kept, BuiltinFunction::Power)[0], minus_x);
        Ok(())
    });
}

#[test]
fn towers_over_reduced_powers_of_minus_one_multiply() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let i = minus_one_power(ctx, 1, 2);
        assert_eq!(power(ctx, i, 1, 2), minus_one_power(ctx, 1, 4));
        assert_eq!(
            power(ctx, minus_one_power(ctx, 1, 3), 1, 2),
            minus_one_power(ctx, 1, 6)
        );
        assert_eq!(
            power(ctx, minus_one_power(ctx, 2, 3), 3, 2),
            integer(ctx, -1)
        );
        assert_eq!(
            power(ctx, minus_one_power(ctx, 2, 3), -1, 2),
            minus_one_power(ctx, -1, 3)
        );
        // -I = (-1)^(-1/2), so (-I)^(1/2) = (-1)^(-1/4) = -(-1)^(3/4).
        let minus_i = ctx.multiply(integer(ctx, -1), i)?;
        assert_eq!(power(ctx, minus_i, 1, 2), minus_one_power(ctx, -1, 4));
        assert_eq!(
            minus_one_power(ctx, -1, 4),
            times(ctx, &[integer(ctx, -1), minus_one_power(ctx, 3, 4)])
        );
        // A symbolic outer exponent multiplies too.
        let x = symbol(ctx, "x");
        let third = fraction(ctx, 1, 3);
        assert_eq!(
            ctx.power(minus_one_power(ctx, 1, 3), x)?,
            ctx.power(integer(ctx, -1), ctx.multiply(third, x)?)?
        );
        Ok(())
    });
}

/// `(-r)^(n/d)` reached three ways: directly, as `r^(n/d) (-1)^(n/d)`, and
/// as the tower `((-r)^(1/d))^n`. Equal values must be the same node.
#[test]
#[ignore = "slow: seeded property sweep"]
fn negative_bases_reach_one_node_by_every_route() {
    with_context(|ctx| {
        let mut generator = super::properties::Generator(0x2e9a7);
        for _ in 0..256 {
            let top = generator.next(64) + 1;
            let bottom = generator.next(4) + 1;
            let magnitude = fraction(ctx, top, bottom);
            let denominator = generator.next(5) + 2;
            let numerator = generator.next(4 * denominator + 1) - 2 * denominator;
            if numerator % denominator == 0 {
                continue;
            }
            let negative = fraction(ctx, -top, bottom);
            let exponent = fraction(ctx, numerator, denominator);
            let direct = ctx.power(negative, exponent)?;
            let split = ctx.multiply(
                ctx.power(magnitude, exponent)?,
                ctx.power(integer(ctx, -1), exponent)?,
            )?;
            assert_eq!(
                direct, split,
                "(-{top}/{bottom})^({numerator}/{denominator})"
            );
            let root = power(ctx, negative, 1, denominator);
            let tower = ctx.power(root, integer(ctx, numerator))?;
            assert_eq!(
                direct, tower,
                "(-{top}/{bottom})^({numerator}/{denominator})"
            );
            // The sign joins the coefficient: never a power of a negative number.
            let mut pending = vec![direct];
            while let Some(e) = pending.pop() {
                if let NodeView::Call {
                    function,
                    arguments,
                } = ctx.view(e)?
                {
                    if function == BuiltinFunction::Power.id() {
                        if let NodeView::Integer(value) = ctx.view(arguments[0])? {
                            assert!(value.signum() > 0 || value.to_i64() == Some(-1));
                        }
                        assert!(
                            !matches!(ctx.view(arguments[0])?, NodeView::Rational(value) if value.numerator().signum() < 0)
                        );
                    }
                    pending.extend_from_slice(arguments);
                }
            }
        }
        Ok(())
    });
}
