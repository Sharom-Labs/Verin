//! Rational powers of -1: `(-1)^r = exp(iπr)` reaches `(-1)^f` or
//! `-(-1)^f` with `0 < f < 1`, so `I = (-1)^(1/2)` and `-I = -(-1)^(1/2)`.
use super::*;
use std::collections::HashMap;

fn minus_one_power(ctx: &Ctx<'_>, top: i64, bottom: i64) -> Expr {
    ctx.power(integer(ctx, -1), fraction(ctx, top, bottom))
        .unwrap()
}

fn negate(ctx: &Ctx<'_>, e: Expr) -> Expr {
    ctx.multiply(integer(ctx, -1), e).unwrap()
}

#[test]
fn powers_of_the_imaginary_unit_cycle() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let i = minus_one_power(ctx, 1, 2);
        assert_eq!(
            arguments(ctx, i, BuiltinFunction::Power),
            &[integer(ctx, -1), fraction(ctx, 1, 2)]
        );
        let minus_i = negate(ctx, i);
        assert_eq!(ctx.power(i, integer(ctx, 2))?, integer(ctx, -1));
        assert_eq!(ctx.power(i, integer(ctx, 3))?, minus_i);
        assert_eq!(ctx.power(i, integer(ctx, 4))?, integer(ctx, 1));
        assert_eq!(ctx.power(i, integer(ctx, 5))?, i);
        assert_eq!(ctx.power(i, integer(ctx, -1))?, minus_i);
        assert_eq!(minus_one_power(ctx, 7, 2), minus_i);
        assert_eq!(minus_one_power(ctx, -1, 2), minus_i);
        assert_eq!(minus_one_power(ctx, -3, 2), i);
        assert_eq!(ctx.multiply(i, ctx.multiply(i, i)?)?, minus_i);
        assert_eq!(
            ctx.multiply(integer(ctx, 2), ctx.multiply(i, ctx.multiply(i, i)?)?)?,
            ctx.multiply(integer(ctx, -2), i)?
        );
        Ok(())
    });
}

#[test]
fn other_denominators_keep_an_exponent_between_zero_and_one() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let third = minus_one_power(ctx, 1, 3);
        let two_thirds = minus_one_power(ctx, 2, 3);
        assert_eq!(
            arguments(ctx, two_thirds, BuiltinFunction::Power),
            &[integer(ctx, -1), fraction(ctx, 2, 3)]
        );
        assert_eq!(minus_one_power(ctx, 5, 3), negate(ctx, two_thirds));
        assert_eq!(minus_one_power(ctx, -1, 3), negate(ctx, two_thirds));
        assert_eq!(minus_one_power(ctx, 4, 3), negate(ctx, third));
        assert_eq!(minus_one_power(ctx, 7, 3), third);
        assert_eq!(minus_one_power(ctx, -7, 3), negate(ctx, two_thirds));
        assert_eq!(ctx.multiply(third, third)?, two_thirds);
        assert_eq!(ctx.multiply(two_thirds, two_thirds)?, negate(ctx, third));
        assert_eq!(ctx.multiply(third, two_thirds)?, integer(ctx, -1));
        Ok(())
    });
}

#[test]
fn expanded_gaussian_product_collects_to_one_term() {
    let _test = verin_test_support::start();
    // (1 + I)(2 + I)(3 + I) multiplied out term by term is 10 I; the term
    // I·I·I is one product, which merges to (-1)^(3/2) before reducing.
    with_context(|ctx| {
        let i = minus_one_power(ctx, 1, 2);
        let mut terms = Vec::new();
        for choice in 0..8 {
            let factors: Vec<Expr> = [1, 2, 3]
                .into_iter()
                .enumerate()
                .map(|(bit, real)| {
                    if choice >> bit & 1 == 1 {
                        i
                    } else {
                        integer(ctx, real)
                    }
                })
                .collect();
            terms.push(ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?);
        }
        assert_eq!(
            ctx.construct_builtin(BuiltinFunction::Add, &terms)?,
            ctx.multiply(integer(ctx, 10), i)?
        );
        Ok(())
    });
}

/// `c (-1)^θ` with `c > 0` and `0 <= θ < 2`, the exact value of a product
/// of rationals and rational powers of -1, read independently of the rule.
fn polar(ctx: &Ctx<'_>, e: Expr) -> (Rational, Rational) {
    let run = ctx.run();
    let two = Rational::from_integer(Integer::from_i64(2));
    let from_number = |value: Rational| {
        if value.numerator().signum() < 0 {
            (value.negate(), Rational::from_integer(Integer::ONE))
        } else {
            (value, Rational::from_integer(Integer::ZERO))
        }
    };
    let (magnitude, mut angle) = match ctx.view(e).unwrap() {
        NodeView::Integer(value) => from_number(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => from_number(value.clone()),
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Power.id() => {
            assert_eq!(arguments[0], integer(ctx, -1));
            let NodeView::Rational(exponent) = ctx.view(arguments[1]).unwrap() else {
                panic!("unexpected exponent");
            };
            (Rational::from_integer(Integer::ONE), exponent.clone())
        }
        NodeView::Call {
            function,
            arguments,
        } => {
            assert_eq!(function, BuiltinFunction::Multiply.id());
            let mut magnitude = Rational::from_integer(Integer::ONE);
            let mut angle = Rational::from_integer(Integer::ZERO);
            for &argument in arguments {
                let (size, turn) = polar(ctx, argument);
                magnitude = magnitude.multiply(&size, run).unwrap();
                angle = angle.add(&turn, run).unwrap();
            }
            (magnitude, angle)
        }
        _ => panic!("unexpected value"),
    };
    while angle >= two {
        angle = angle.subtract(&two, run).unwrap();
    }
    while angle.numerator().signum() < 0 {
        angle = angle.add(&two, run).unwrap();
    }
    (magnitude, angle)
}

/// Canonical: a number, `(-1)^f`, `c (-1)^f` with `0 < f < 1`.
fn assert_canonical(ctx: &Ctx<'_>, e: Expr) {
    let factor = match ctx.view(e).unwrap() {
        NodeView::Integer(_) | NodeView::Rational(_) => return,
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => {
            assert_eq!(arguments.len(), 2);
            assert!(matches!(
                ctx.view(arguments[0]).unwrap(),
                NodeView::Integer(_) | NodeView::Rational(_)
            ));
            arguments[1]
        }
        _ => e,
    };
    let exponent = arguments(ctx, factor, BuiltinFunction::Power)[1];
    let NodeView::Rational(exponent) = ctx.view(exponent).unwrap() else {
        panic!("integer exponent");
    };
    assert!(exponent.numerator().signum() > 0 && exponent.numerator() < exponent.denominator());
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn products_of_minus_one_powers_are_exact_and_canonical() {
    with_context(|ctx| {
        let mut generator = super::properties::Generator(0x1_0e9a);
        let run = ctx.run();
        let mut seen: HashMap<(Rational, Rational), Expr> = HashMap::new();
        for _ in 0..256 {
            let coefficient = generator.next(7) - 3;
            let coefficient = integer(ctx, if coefficient == 0 { 1 } else { coefficient });
            let mut factors = vec![coefficient];
            let mut expected = polar(ctx, coefficient);
            for _ in 0..generator.next(4) + 1 {
                let bottom = generator.next(6) + 1;
                let top = generator.next(4 * bottom + 1) - 2 * bottom;
                let value = Rational::new(Integer::from_i64(top), Integer::from_i64(bottom), run)?;
                expected.1 = expected.1.add(&value, run)?;
                factors.push(minus_one_power(ctx, top, bottom));
            }
            let mut product = integer(ctx, 1);
            for _ in 0..factors.len() {
                let index = generator.next(factors.len() as i64) as usize;
                product = ctx.multiply(product, factors.swap_remove(index))?;
            }
            assert_canonical(ctx, product);
            let value = polar(ctx, product);
            let (magnitude, angle) = &value;
            assert_eq!(*magnitude, expected.0);
            let mut difference = angle.subtract(&expected.1, run)?;
            let two = Rational::from_integer(Integer::from_i64(2));
            while difference.numerator().signum() < 0 {
                difference = difference.add(&two, run)?;
            }
            let (_, remainder) = difference
                .numerator()
                .divide_floor(&Integer::from_i64(2), run)?;
            assert!(difference.is_integer() && remainder.is_zero());
            if let Some(&earlier) = seen.get(&value) {
                assert_eq!(earlier, product);
            }
            seen.insert(value, product);
        }
        assert!(seen.len() > 32);
        Ok(())
    });
}
