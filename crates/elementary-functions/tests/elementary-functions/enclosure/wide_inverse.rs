//! Independent linear series bounds for wide logarithms and arctangents.

use super::*;
use verin_arithmetic::{Ball, Dyadic};
use verin_execution::Run;

/// Sum an odd series with positive argument p/q < 1/2. The error in
/// each power is <4/3 grid units by geometric contraction, the term
/// division adds <1 unit, and the final tail is <2 grid units.
fn odd_series(p: u64, q: u64, alternating: bool, fine: u64, run: &Run) -> (Integer, u64) {
    let floor = |n: &Integer, d| n.divide_floor(&Integer::from_u64(d), run).unwrap().0;
    let numerator = Integer::from_u64(p * p);
    let mut power = floor(&Integer::from_u64(p).shift_left(fine), q);
    let mut j = 0;
    let mut sum = Integer::ZERO;
    while !power.is_zero() {
        let term = floor(&power, 2 * j + 1);
        sum = if alternating && j % 2 != 0 {
            sum.subtract(&term)
        } else {
            sum.add(&term)
        };
        power = floor(&power.multiply(&numerator, run).unwrap(), q * q);
        j += 1;
    }
    (sum, 3 * j + 2)
}

fn contains(reference: &Ball, actual: &Region, bits: u64) {
    let difference = actual
        .real
        .midpoint()
        .subtract(reference.midpoint())
        .unwrap()
        .abs();
    let bound = difference.add(reference.radius()).unwrap();
    assert!(bound <= *actual.real.radius());
    assert!(actual.imaginary.is_exact() && actual.imaginary.midpoint().is_zero());
    assert!(actual.narrower_than(bits as i64 - 8));
}

#[test]
#[ignore = "slow: independent linear series at 17,000 bits"]
fn wide_inverse_functions_enclose_independent_series_bounds() {
    with_ctx(|ctx| {
        let bits = 17_000;
        let fine = bits + 80;
        let exponent = -(fine as i64);
        let arctan = ctx.registry().function("arctan").unwrap();
        for (p, q) in [(511, 1024), (63, 128)] {
            let (angle, angle_error) = odd_series(p, q, true, fine, ctx.run());
            let radius = Dyadic::from_parts(Integer::from_u64(angle_error), exponent).unwrap();
            for sign in [-1, 1] {
                let point = Region::exact(
                    ctx,
                    &rational(ctx, sign * p as i64, q as i64),
                    &rational(ctx, 0, 1),
                );
                let value = if sign < 0 {
                    angle.negate()
                } else {
                    angle.clone()
                };
                let centre = Dyadic::from_parts(value, exponent).unwrap();
                contains(
                    &Ball::new(centre, &radius)?,
                    &enclose(ctx, arctan, &[point], bits)?,
                    bits,
                );
            }
        }
        // log(y) = 2 atanh((y - 1)/(y + 1)), with y on both sides of one.
        let log = ctx.registry().function("log").unwrap();
        for n in [385_i64, 639] {
            let (value, error) =
                odd_series(n.abs_diff(512), (n + 512) as u64, false, fine, ctx.run());
            let value = if n < 512 { value.negate() } else { value };
            let centre = Dyadic::from_parts(value.shift_left(1), exponent).unwrap();
            let radius = Dyadic::from_parts(Integer::from_u64(2 * error), exponent).unwrap();
            let point = Region::exact(ctx, &rational(ctx, n, 512), &rational(ctx, 0, 1));
            contains(
                &Ball::new(centre, &radius)?,
                &enclose(ctx, log, &[point], bits)?,
                bits,
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: independent linear series at 66,000 bits"]
fn short_ratios_enclose_independent_series_at_blocked_precision() {
    with_ctx(|ctx| {
        let bits = 66_000;
        let fine = bits + 80;
        let exponent = -(fine as i64);
        for (name, argument, p, q, alternating) in [
            ("arctan", rational(ctx, 1, 64), 1, 64, true),
            ("arctan", rational(ctx, 3, 64), 3, 64, true),
            ("log", rational(ctx, 63, 64), 1, 127, false),
            ("log", rational(ctx, 61, 64), 3, 125, false),
        ] {
            let function = ctx.registry().function(name).unwrap();
            let (sum, error) = odd_series(p, q, alternating, fine, ctx.run());
            let (sum, error) = if alternating {
                (sum, error)
            } else {
                (sum.shift_left(1).negate(), 2 * error)
            };
            let radius = Dyadic::from_parts(Integer::from_u64(error), exponent)?;
            let reference = Ball::new(Dyadic::from_parts(sum, exponent)?, &radius)?;
            let point = Region::exact(ctx, &argument, &rational(ctx, 0, 1));
            contains(&reference, &enclose(ctx, function, &[point], bits)?, bits);
        }
        Ok(())
    });
}
