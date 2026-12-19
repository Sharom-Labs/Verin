//! An optional one-word witness for a real binary approximation. The
//! compact interval is checked against the original ball, then against
//! the requested rounding cell. Neither conversion assumes a rounded
//! midpoint is itself a bound.

use verin_arithmetic::{Ball, Dyadic, Integer, Rational};
use verin_kernel::Error;

const FRACTION_BITS: i64 = 57;
const LEADING: u64 = 1 << FRACTION_BITS;
const EXPONENT_BIAS: i64 = 32;
const SIGN: u64 = 1 << 63;

/// The magnitude is in `[centre - 1, centre + 1] * 2^grid`. The leading
/// bit is implicit, leaving room for the sign and six exponent bits.
pub(crate) fn encode(ball: &Ball, bits: u64) -> Option<i64> {
    if bits > FRACTION_BITS as u64 || ball.is_exact() {
        return None;
    }
    let (midpoint, radius) = (ball.midpoint(), ball.radius());
    let word = midpoint.mantissa().to_i64()?;
    if word == 0 {
        return None;
    }
    let width = u64::from(64 - word.unsigned_abs().leading_zeros());
    let top = midpoint.exponent().checked_add(width as i64 - 1)?;
    if !(-EXPONENT_BIAS..EXPONENT_BIAS).contains(&top) {
        return None;
    }
    let grid = top - FRACTION_BITS;
    let base = grid.min(midpoint.exponent()).min(radius.exponent());
    let shift = |e: i64| e.checked_sub(base).filter(|d| *d <= 60);
    let unit_shift = shift(grid)?;
    let unit = 1_i128 << unit_shift;
    let m = i128::from(word.unsigned_abs()) << shift(midpoint.exponent())?;
    let r = i128::from(radius.mantissa().to_i64()?) << shift(radius.exponent())?;
    // All aligned operands have at most 124 bits. On the compact grid
    // round only to choose a centre; the comparisons certify the widening.
    let centre = u64::try_from((m + unit / 2) >> unit_shift).ok()?;
    if !(LEADING..2 * LEADING).contains(&centre)
        || (i128::from(centre - 1) << unit_shift) > m - r
        || (i128::from(centre + 1) << unit_shift) < m + r
    {
        return None;
    }
    if nearest(centre - 1, bits) != nearest(centre + 1, bits) {
        return None;
    }
    let exponent = ((top + EXPONENT_BIAS) as u64) << FRACTION_BITS;
    let sign = if word < 0 { SIGN } else { 0 };
    Some((sign | exponent | (centre - LEADING)) as i64)
}

/// Nearest-even in units of the original grid, including a change of
/// binade between endpoints. The original sign does not affect agreement.
fn nearest(m: u64, bits: u64) -> u64 {
    let drop = u64::from(64 - m.leading_zeros()).saturating_sub(bits);
    if drop == 0 {
        return m;
    }
    let low = m & ((1 << drop) - 1);
    let half = 1 << (drop - 1);
    let head = m >> drop;
    (head + u64::from(low > half || (low == half && head & 1 != 0))) << drop
}

pub(crate) fn bounds(word: i64) -> Result<(Rational, Rational), Error> {
    let word = word as u64;
    let centre = (LEADING | (word & (LEADING - 1))) as i64;
    let top = (((word & !SIGN) >> FRACTION_BITS) as i64) - EXPONENT_BIAS;
    let grid = top - FRACTION_BITS;
    let (lo, hi) = if word & SIGN == 0 {
        (centre - 1, centre + 1)
    } else {
        (-centre - 1, -centre + 1)
    };
    let exact = |mantissa| -> Result<_, Error> {
        Ok(Dyadic::from_parts(Integer::from_i64(mantissa), grid)?.to_rational())
    };
    Ok((exact(lo)?, exact(hi)?))
}
