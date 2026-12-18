use super::properties::Generator;
use super::*;

#[test]
fn a_lambda_body_is_canonical() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let slot = ctx.slot(0)?;
        let (zero, one, minus_one) = (integer(ctx, 0), integer(ctx, 1), integer(ctx, -1));
        let doubled = ctx.multiply(integer(ctx, 2), slot)?;
        let negated = ctx.multiply(minus_one, doubled)?;
        assert_eq!(
            arguments(ctx, negated, BuiltinFunction::Multiply),
            &[integer(ctx, -2), slot]
        );
        assert_eq!(ctx.add(slot, ctx.multiply(minus_one, slot)?)?, zero);
        assert_eq!(ctx.multiply(slot, slot)?, ctx.power(slot, integer(ctx, 2))?);
        assert_eq!(ctx.power(slot, zero)?, one);
        // Cancelling still keeps the pole, inside the body.
        let cancelled = ctx.multiply(slot, ctx.power(slot, minus_one)?)?;
        let NodeView::Guarded { value, .. } = ctx.view(cancelled)? else {
            panic!("lost the condition #1 ≠ 0");
        };
        assert_eq!(value, one);
        Ok(())
    });
}

/// Whether `left` (in the slot) and `right` (in `x`) are the same tree with
/// the slot for `x`: no reconstruction, so an unmerged product differs.
fn same_shape(ctx: &Ctx<'_>, left: Expr, right: Expr, slot: Expr, x: Expr) -> bool {
    if left == slot || right == x {
        return left == slot && right == x;
    }
    match (ctx.view(left).unwrap(), ctx.view(right).unwrap()) {
        (
            NodeView::Call {
                function,
                arguments,
            },
            NodeView::Call {
                function: other,
                arguments: others,
            },
        ) => {
            function == other
                && arguments.len() == others.len()
                && arguments
                    .iter()
                    .zip(others)
                    .all(|(&a, &b)| same_shape(ctx, a, b, slot, x))
        }
        (
            NodeView::Guarded { value, conditions },
            NodeView::Guarded {
                value: other,
                conditions: others,
            },
        ) => {
            same_shape(ctx, value, other, slot, x)
                && conditions.len() == others.len()
                && conditions
                    .iter()
                    .zip(others)
                    .all(|(&a, &b)| same_shape(ctx, a, b, slot, x))
        }
        _ => left == right,
    }
}

/// Random sums, products, and integer powers of small rationals and one
/// variable, built the same way in a slot and in a symbol, have the same
/// shape: a lambda body is as canonical as any expression.
#[test]
fn slot_expressions_take_the_shape_of_symbol_expressions() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (slot, x) = (ctx.slot(0)?, symbol(ctx, "x"));
        let mut generator = Generator(0x5107);
        for _ in 0..12 {
            let mut built = [integer(ctx, 1); 2];
            for _ in 0..4 {
                let choice = generator.next(4);
                let number = fraction(ctx, generator.next(7) - 3, generator.next(3) + 1);
                let exponent = integer(ctx, generator.next(4));
                for (index, variable) in [slot, x].into_iter().enumerate() {
                    let current = built[index];
                    built[index] = match choice {
                        0 => ctx.add(current, ctx.multiply(number, variable)?)?,
                        1 => ctx.multiply(current, ctx.add(number, variable)?)?,
                        2 => ctx.multiply(number, ctx.multiply(current, variable)?)?,
                        _ => ctx.power(ctx.add(current, variable)?, exponent)?,
                    };
                }
            }
            assert!(same_shape(ctx, built[0], built[1], slot, x));
        }
        Ok(())
    });
}
