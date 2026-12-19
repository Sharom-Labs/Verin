//! Independent linear sums at a finer scale than the requested enclosures.

use super::*;
use verin_arithmetic::Dyadic;
use verin_execution::Run;

fn floor(n: &Integer, d: u64, run: &Run) -> Integer {
    n.divide_floor(&Integer::from_u64(d), run).unwrap().0
}

/// `floor(unit / k^(2j+1))`, from repeated divisions by k²; nesting the
/// floors gives the exact floor since all divisors are positive integers.
fn odd_sum(unit: &Integer, k: u64, alternating: bool, run: &Run) -> (Integer, u64) {
    let mut power = floor(unit, k, run);
    let mut sum = Integer::ZERO;
    let mut j = 0;
    while !power.is_zero() {
        let term = floor(&power, 2 * j + 1, run);
        sum = if alternating && j % 2 == 1 {
            sum.subtract(&term)
        } else {
            sum.add(&term)
        };
        power = floor(&power, k * k, run);
        j += 1;
    }
    // One unit per floored term, plus at most two for the entire tail.
    (sum, j + 2)
}

const BITS: u64 = 1_024;
const FINE: u64 = BITS + 80;

fn check(ctx: &Ctx<'_>, name: &str, args: &[Region], approximate: Integer, error: u64) {
    let function = ctx.registry().function(name).unwrap();
    let midpoint = Dyadic::from_parts(approximate, -(FINE as i64)).unwrap();
    let radius = Dyadic::from_parts(Integer::from_u64(error), -(FINE as i64)).unwrap();
    // Ascending and then descending requests cross the short-series
    // boundary and exercise both a constant's cold and reused enclosures.
    for bits in [53, 64, 88, BITS, 53] {
        let actual = enclose(ctx, function, args, bits).unwrap();
        assert!(actual.narrower_than(bits as i64 - 8));
        let difference = actual.real.midpoint().subtract(&midpoint).unwrap().abs();
        assert!(
            difference.add(&radius).unwrap() <= *actual.real.radius(),
            "{name} at {bits} bits"
        );
    }
}

#[test]
fn high_precision_pi_contains_an_independent_bound() {
    with_ctx(|ctx| {
        let unit = Integer::ONE.shift_left(FINE);
        // π/4 = atan(1/2) + atan(1/3), a different identity from Machin.
        let (half, half_err) = odd_sum(&unit, 2, true, ctx.run());
        let (third, third_err) = odd_sum(&unit, 3, true, ctx.run());
        check(
            ctx,
            "pi",
            &[],
            half.add(&third).shift_left(2),
            4 * (half_err + third_err),
        );
        Ok(())
    });
}

#[test]
fn high_precision_log_two_contains_an_independent_bound() {
    with_ctx(|ctx| {
        let unit = Integer::ONE.shift_left(FINE);
        // log 2 = log(3/2) + log(4/3) = 2(atanh(1/5) + atanh(1/7)).
        let (fifth, fifth_err) = odd_sum(&unit, 5, false, ctx.run());
        let (seventh, seventh_err) = odd_sum(&unit, 7, false, ctx.run());
        let two = Region::exact(ctx, &rational(ctx, 2, 1), &rational(ctx, 0, 1));
        check(
            ctx,
            "log",
            &[two],
            fifth.add(&seventh).shift_left(1),
            2 * (fifth_err + seventh_err),
        );
        Ok(())
    });
}

#[test]
fn high_precision_e_contains_an_independent_bound() {
    with_ctx(|ctx| {
        // Direct descending factorial terms: floor(unit/n!) via nested floors.
        let mut term = Integer::ONE.shift_left(FINE);
        let mut e = term.clone();
        let mut n = 1;
        loop {
            term = floor(&term, n, ctx.run());
            if term.is_zero() {
                break;
            }
            e = e.add(&term);
            n += 1;
        }
        check(ctx, "E", &[], e, n + 2);
        Ok(())
    });
}
