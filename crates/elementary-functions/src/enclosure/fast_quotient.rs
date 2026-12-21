//! Runtime fixed-grid quotient via Newton reciprocal, then exact correction.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::fixed::{Result, bits, power_of_two, shift_right};

fn normalized_prefix(d: &Integer, length: u64, width: u64) -> Integer {
    if width >= length {
        d.shift_left(width - length)
    } else {
        shift_right(d, length - width)
    }
}

/// Approximate the reciprocal of `d / 2^length` on a `width`-bit grid.
/// The normalized divisor lies in [1/2, 1). With error at most 16 units
/// on the old grid, Newton squares the error. Growing to at most twice
/// the old width minus eight gives at most one unit of iteration error.
/// Truncating the divisor costs fewer than nine units (the iterate is
/// less than three). Truncating the residual and the result together
/// costs less than two more units.
fn reciprocal(d: &Integer, length: u64, goal: u64, run: &Run) -> Result<Integer> {
    let mut width = 63;
    let mut r = power_of_two(2 * width)
        .divide_floor(&normalized_prefix(d, length, width), run)?
        .0;
    while width < goal {
        let mut next = goal;
        while next > 2 * width - 8 {
            next = next.div_ceil(2) + 4;
        }
        let prefix = normalized_prefix(d, length, next);
        // r' = r + r(1 - d*r). Keeping the identity out of the
        // product leaves only the short residual; the exact shift of r
        // does not consume a rounding unit.
        let residual = power_of_two(next + width).subtract(&prefix.multiply_wide(&r, run)?);
        // Low residual bits contribute less than 3/64 of an output
        // unit, since r < 3·2^width. Drop them before the product.
        let drop = width - 6;
        let residual = shift_right(&residual, drop);
        let product = super::series_multiply::multiply(&r, &residual, run)?;
        let correction = shift_right(&product, 2 * width - drop);
        r = r.shift_left(next - width).add(&correction);
        width = next;
    }
    Ok(r)
}

/// Exact fixed-point floor. The Newton estimate is only a suggestion:
/// verify it with the remainder, correcting it by one in either direction.
pub(super) fn quotient(n: &Integer, d: &Integer, scale: u64, run: &Run) -> Result<Integer> {
    Ok(divide_scaled(n, d, scale, run)?.0)
}

/// Quotient and remainder of nonnegative `n` by positive `d`.
pub(super) fn divide(n: &Integer, d: &Integer, run: &Run) -> Result<(Integer, Integer)> {
    divide_scaled(n, d, 0, run)
}

pub(super) fn divide_scaled(
    n: &Integer,
    d: &Integer,
    scale: u64,
    run: &Run,
) -> Result<(Integer, Integer)> {
    let length = bits(d);
    let qbits = i128::from(bits(n)) + i128::from(scale) - i128::from(length);
    if length < 2_048 || qbits < 2_048 || n.is_negative() || d.is_negative() {
        return n.shift_left(scale).divide_floor(d, run);
    }
    let estimate = estimate(n, d, scale, length, qbits as u64, run)?;
    let rem = n
        .shift_left(scale)
        .subtract(&estimate.multiply_wide(d, run)?);
    // Eight guard bits give less than one integer of error before taking
    // the floor. Check the exact remainder even after a correction.
    let (q, rem) = if rem.is_negative() {
        (estimate.subtract(&Integer::ONE), rem.add(d))
    } else if &rem >= d {
        (estimate.add(&Integer::ONE), rem.subtract(d))
    } else {
        return Ok((estimate, rem));
    };
    if rem.is_negative() || &rem >= d {
        return n.shift_left(scale).divide_floor(d, run);
    }
    Ok((q, rem))
}

/// Fixed-grid quotient estimate. The reciprocal error contributes less
/// than 16/256 to the real quotient; dropping low dividend bits contributes
/// less than 3/65536. Truncating the product costs less than one more unit.
fn estimate(
    n: &Integer,
    d: &Integer,
    scale: u64,
    length: u64,
    qbits: u64,
    run: &Run,
) -> Result<Integer> {
    let goal = qbits + 8;
    let r = reciprocal(d, length, goal, run)?;
    // The omitted low bits of n contribute <3/2^16 to the estimate.
    // Multiplying only its leading bits keeps this product at the size
    // of the desired quotient, even if both input operands are wider.
    let drop = bits(n).saturating_sub(goal + 8);
    let product = super::series_multiply::multiply(&shift_right(n, drop), &r, run)?;
    Ok(shift_right(&product, length + goal - scale - drop))
}

/// Fixed-grid quotient within two units of the exact, unrounded answer.
/// Used only when the caller can propagate this error rather than needing
/// to pay for the exact verification product.
pub(super) fn approximate(n: &Integer, d: &Integer, scale: u64, run: &Run) -> Result<Integer> {
    let length = bits(d);
    let qbits = i128::from(bits(n)) + i128::from(scale) - i128::from(length);
    if length >= 2_048 && qbits >= 2_048 && !n.is_negative() && !d.is_negative() {
        estimate(n, d, scale, length, qbits as u64, run)
    } else {
        super::fixed::quotient(n, d, scale, run)
    }
}

/// Exact division of a nonnegative integer by a positive 32-bit divisor.
/// Use base 2^32 steps so both the divisor and the carry-extended digit
/// fit in a native word, instead of invoking multiword division per limb.
pub(super) fn short(n: &Integer, d: u32) -> Integer {
    debug_assert!(!n.is_negative() && d != 0);
    let d = u64::from(d);
    let limbs = n.magnitude_limbs();
    let mut result = vec![0; limbs.len()];
    let mut rem = 0;
    for (&limb, q) in limbs.iter().zip(&mut result).rev() {
        let high = (rem << 32) | (limb >> 32);
        let q_high = high / d;
        let low = ((high - q_high * d) << 32) | (limb & 0xffff_ffff);
        let q_low = low / d;
        rem = low - q_low * d;
        *q = (q_high << 32) | q_low;
    }
    Integer::from_sign_and_limbs(false, result)
}

/// Wide real-ball division for numerical kernels. Use the same quotient
/// perturbation bound as `Ball::divide`, with a two-cell approximation bound
/// for the midpoint. The expensive division is only on fixed-point words.
pub(super) fn divide_ball(
    a: &verin_arithmetic::Ball,
    b: &verin_arithmetic::Ball,
    precision: u64,
    run: &Run,
) -> Result<verin_arithmetic::Ball> {
    use super::intervals::{product_down, product_up, quotient_up};
    use verin_arithmetic::{Dyadic, Rounding};
    let (m, n) = (a.midpoint(), b.midpoint());
    let bm = n.mantissa();
    if precision < 8_192 || bm.bit_length() < 4_096 || m.is_zero() || b.contains_zero() {
        return a.divide(b, precision, run);
    }
    let am = m.mantissa();
    let scale =
        i128::from(precision) + i128::from(bm.bit_length()) - i128::from(am.bit_length()) + 2;
    let exponent = i128::from(m.exponent()) - i128::from(n.exponent()) - scale;
    let (Ok(scale), Ok(exponent)) = (u64::try_from(scale), i64::try_from(exponent)) else {
        return a.divide(b, precision, run);
    };
    let mut q = approximate(&am.abs(), &bm.abs(), scale, run)?;
    if m.is_negative() != n.is_negative() {
        q = q.negate();
    }
    let center = super::fixed::to_ball(q, 2, exponent)?;
    if a.radius().is_zero() && b.radius().is_zero() {
        return Ok(center);
    }
    const UP: Rounding = Rounding::TowardPositiveInfinity;
    const DOWN: Rounding = Rounding::TowardNegativeInfinity;
    let n_abs = n.abs();
    let n_low = n_abs.round(32, DOWN)?.0;
    let gap = n_low.subtract_rounded(b.radius(), 32, DOWN)?.0;
    if gap <= Dyadic::ZERO {
        return a.divide(b, precision, run);
    }
    let left = product_up(&m.abs().round(32, UP)?.0, b.radius(), run)?;
    let right = product_up(&n_abs.round(32, UP)?.0, a.radius(), run)?;
    let numerator = left.add_rounded(&right, 32, UP)?.0;
    let denominator = product_down(&n_low, &gap, run)?;
    super::balls::widen(center, &quotient_up(&numerator, &denominator, run)?)
}
