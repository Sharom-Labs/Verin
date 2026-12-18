//! Soundness of the rules at exact points: the value of the call as
//! written (its argument evaluated, then the function's enclosure) must
//! overlap the value of what construction returned. Overlap is necessary
//! for equality, so a disjoint pair is a wrong rule.

use std::collections::HashMap;

use super::*;

struct Generator(u64);

impl Generator {
    fn next(&mut self, bound: i64) -> i64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) as i64 % bound
    }

    fn rational(&mut self, ctx: &Ctx<'_>) -> Rational {
        rational(ctx, self.next(41) - 20, self.next(7) + 1)
    }
}

/// `function(argument)` as written, evaluated at `point`, against the
/// constructed result. A construction that raises must be at a point where
/// the call is undefined, which the enclosure reports too.
fn sound(
    ctx: &Ctx<'_>,
    function: BuiltinFunction,
    argument: Expr,
    point: &HashMap<Expr, Rational>,
) -> bool {
    let Some(value) = evaluate(ctx, argument, point) else {
        return true;
    };
    let written = enclose(ctx, function.id(), &[value], PRECISION);
    match call(ctx, function, argument) {
        Ok(result) => match (written, evaluate(ctx, result, point)) {
            (Ok(written), Some(constructed)) => written.overlaps(&constructed),
            // Outside the fragment, or undecidable at this precision.
            _ => true,
        },
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        }) => written.is_err(),
        Err(error) => panic!("unexpected error {error:?}"),
    }
}

#[test]
#[ignore = "slow: sweeps rational multiples of π through every rule"]
fn multiples_of_pi_are_sound() {
    with_ctx(|ctx| {
        let point = HashMap::new();
        let i = i(ctx);
        for denominator in [1, 2, 3, 4, 5, 6, 12] {
            for numerator in -13..=13 {
                let angle = pi_times(ctx, numerator, denominator);
                for function in [
                    BuiltinFunction::Sin,
                    BuiltinFunction::Cos,
                    BuiltinFunction::Tan,
                ] {
                    assert!(
                        sound(ctx, function, angle, &point),
                        "{function:?}({numerator}π/{denominator})"
                    );
                }
                let imaginary = ctx.multiply(angle, i)?;
                assert!(
                    sound(ctx, BuiltinFunction::Exp, imaginary, &point),
                    "exp({numerator}πi/{denominator})"
                );
            }
        }
        Ok(())
    })
}

#[test]
#[ignore = "slow: random exact points through the symbolic rules"]
fn symbolic_rules_are_sound_at_random_points() {
    with_ctx(|ctx| {
        let mut generator = Generator(0xceda);
        let x = symbol(ctx, "x");
        let r = member(ctx, "r", "Reals");
        let n = member(ctx, "n", "Integers");
        let i = i(ctx);
        let shift =
            |numerator, denominator| ctx.add(x, pi_times(ctx, numerator, denominator)).unwrap();
        let imaginary_shift = |numerator, denominator| {
            let angle = ctx
                .multiply(pi_times(ctx, numerator, denominator), i)
                .unwrap();
            ctx.add(x, angle).unwrap()
        };
        let log = |e| call(ctx, BuiltinFunction::Log, e).unwrap();
        let exp = |e| call(ctx, BuiltinFunction::Exp, e).unwrap();
        let trigonometric = [
            negate(ctx, x),
            ctx.multiply(fraction(ctx, -3, 2), x)?,
            shift(2, 1),
            shift(1, 1),
            shift(-3, 1),
            shift(9, 4),
            shift(-7, 3),
            ctx.add(x, ctx.multiply(pi_times(ctx, 2, 1), n)?)?,
            ctx.add(x, ctx.multiply(pi(ctx), n)?)?,
        ];
        let exponential = [
            imaginary_shift(2, 1),
            imaginary_shift(1, 1),
            imaginary_shift(-5, 2),
            imaginary_shift(7, 3),
            log(x),
            ctx.add(x, ctx.multiply(ctx.multiply(pi_times(ctx, 2, 1), i)?, n)?)?,
        ];
        let logarithm = [
            exp(r),
            exp(ctx.add(r, ctx.multiply(pi_times(ctx, 1, 3), i)?)?),
            exp(ctx.add(r, ctx.multiply(pi_times(ctx, 3, 2), i)?)?),
            exp(x),
        ];
        for _ in 0..12 {
            let mut point = HashMap::new();
            point.insert(x, generator.rational(ctx));
            point.insert(r, generator.rational(ctx));
            point.insert(n, rational(ctx, generator.next(9) - 4, 1));
            for &argument in &trigonometric {
                for function in [
                    BuiltinFunction::Sin,
                    BuiltinFunction::Cos,
                    BuiltinFunction::Tan,
                ] {
                    assert!(
                        sound(ctx, function, argument, &point),
                        "{function:?} at {point:?}"
                    );
                }
            }
            for &argument in &exponential {
                assert!(
                    sound(ctx, BuiltinFunction::Exp, argument, &point),
                    "exp at {point:?}"
                );
            }
            for &argument in &logarithm {
                assert!(
                    sound(ctx, BuiltinFunction::Log, argument, &point),
                    "log at {point:?}"
                );
            }
        }
        Ok(())
    })
}

#[test]
fn rules_are_sound_at_one_point() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let mut point = HashMap::new();
        point.insert(x, rational(ctx, 2, 3));
        let argument = ctx.add(x, pi(ctx))?;
        assert!(sound(ctx, BuiltinFunction::Sin, argument, &point));
        Ok(())
    })
}

/// A random expression of `x` and `y` up to `depth`: numbers, `π`, `ⅈ`,
/// sums, products, powers, and the elementary functions.
fn random_expression(ctx: &Ctx<'_>, generator: &mut Generator, depth: u32) -> Expr {
    let leaf = depth == 0 || generator.next(3) == 0;
    if leaf {
        return match generator.next(6) {
            0 => symbol(ctx, "x"),
            1 => symbol(ctx, "y"),
            2 => int(ctx, generator.next(7) - 3),
            3 => fraction(ctx, generator.next(9) - 4, generator.next(4) + 1),
            4 => pi(ctx),
            _ => i(ctx),
        };
    }
    let a = random_expression(ctx, generator, depth - 1);
    let b = random_expression(ctx, generator, depth - 1);
    let built = match generator.next(6) {
        0 => ctx.add(a, b),
        1 => ctx.multiply(a, b),
        2 => ctx.power(a, int(ctx, generator.next(5) - 2)),
        3 => call(ctx, BuiltinFunction::Exp, a),
        4 => call(ctx, BuiltinFunction::Log, a),
        _ => call(ctx, BuiltinFunction::Sin, a),
    };
    // An undefined combination (`log(0)`) falls back to a leaf.
    built.unwrap_or(a)
}

/// `E^u` and `exp(u)` are one node for every `u` (`Verin.Rules.eulerPower`).
#[test]
fn powers_of_e_are_exponentials() {
    with_ctx(|ctx| {
        let mut generator = Generator(0xe);
        let e = constant(ctx, "E");
        for _ in 0..40 {
            let u = random_expression(ctx, &mut generator, 3);
            let power = ctx.power(e, u)?;
            let exponential = call(ctx, BuiltinFunction::Exp, u)?;
            assert_eq!(power, exponential, "{}", line(ctx, u));
        }
        Ok(())
    })
}
