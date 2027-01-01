//! Small helpers on balls shared by the enclosures.

use verin_arithmetic::{Ball, Dyadic};

use super::fixed::Result;

/// Extra working bits on top of the requested precision: room for the
/// error counts of the series (a few hundred units at most) and for
/// the reductions.
pub(crate) const GUARD: u64 = 24;

pub(crate) fn exact(value: Dyadic) -> Ball {
    Ball::from_dyadic(value)
}

pub(crate) fn one() -> Ball {
    exact(Dyadic::ONE)
}

pub(crate) fn zero() -> Ball {
    exact(Dyadic::ZERO)
}

/// `x · 2^shift`, exactly.
pub(crate) fn scale(x: &Ball, shift: i64) -> Result<Ball> {
    Ball::new(
        x.midpoint().multiply_by_power_of_two(shift)?,
        &x.radius().multiply_by_power_of_two(shift)?,
    )
}

/// `e` with `|d| < 2^e`; very negative for zero.
pub(crate) fn top(d: &Dyadic) -> i64 {
    if d.is_zero() {
        -(1 << 40)
    } else {
        d.exponent() + d.mantissa().bit_length() as i64
    }
}

/// `x` with its radius grown by `spread` (rounded up).
pub(crate) fn widen(x: Ball, spread: &Dyadic) -> Result<Ball> {
    if spread.is_zero() {
        return Ok(x);
    }
    let radius = x.radius().add(spread)?;
    Ball::new(x.midpoint().clone(), &radius)
}

/// The ball of the interval from the lower end of `low` to the upper end of
/// `high` (for a monotone function at the two ends of an argument ball,
/// the lower end is below the upper end).
pub(crate) fn hull(low: &Ball, high: &Ball) -> Result<Ball> {
    let mut lower = low.midpoint().subtract(low.radius())?;
    let mut upper = high.midpoint().add(high.radius())?;
    // An exact sum of `exp(-2^60)` and `exp(2^60)` has too many digits. Move
    // the much smaller end outward instead.
    let (size, other) = (top(&lower), top(&upper));
    if size < other.saturating_sub(WIDEST_SUM) {
        lower = if lower.is_negative() {
            Dyadic::power_of_two(other - WIDEST_SUM).negate()
        } else {
            Dyadic::ZERO
        };
    } else if other < size.saturating_sub(WIDEST_SUM) {
        upper = if upper.is_negative() || upper.is_zero() {
            Dyadic::ZERO
        } else {
            Dyadic::power_of_two(size - WIDEST_SUM)
        };
    }
    let midpoint = lower.add(&upper)?.multiply_by_power_of_two(-1)?;
    let radius = upper.subtract(&lower)?.multiply_by_power_of_two(-1)?;
    Ball::new(midpoint, &radius.abs())
}

/// How many bits the ends of an interval may be apart in an exact sum.
const WIDEST_SUM: i64 = 1 << 16;

/// The extra bits that keep a result near zero accurate relative to its
/// size: `-top(d)` for `|d| < 1`, capped so a pathological input cannot ask
/// for unbounded work.
pub(crate) fn relative_bits(d: &Dyadic, precision: u64) -> u64 {
    let size = top(d);
    if d.is_zero() || size >= 0 {
        return 0;
    }
    let cap = 2 * precision + 64;
    let bits = (-size) as u64;
    if bits < cap { bits } else { cap }
}
