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
/// less than three), and truncating the result costs one more.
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
        let residual = power_of_two(next + width + 1).subtract(&prefix.multiply(&r, run)?);
        r = shift_right(&r.multiply(&residual, run)?, 2 * width);
        width = next;
    }
    Ok(r)
}

/// Exact fixed-point floor. The Newton estimate is only a suggestion:
/// verify it with the remainder, correcting it by one in either direction.
pub(super) fn quotient(n: &Integer, d: &Integer, scale: u64, run: &Run) -> Result<Integer> {
    let length = bits(d);
    let qbits = i128::from(bits(n)) + i128::from(scale) - i128::from(length);
    if length < 2_048 || qbits < 2_048 || n.is_negative() || d.is_negative() {
        return super::fixed::quotient(n, d, scale, run);
    }
    let goal = qbits as u64 + 8;
    let r = reciprocal(d, length, goal, run)?;
    // The omitted low bits of n contribute <3/2^16 to the estimate.
    // Multiplying only its leading bits keeps this product at the size
    // of the desired quotient, even if both input operands are wider.
    let drop = bits(n).saturating_sub(goal + 8);
    let product = shift_right(n, drop).multiply(&r, run)?;
    let estimate = shift_right(&product, length + goal - scale - drop);
    let rem = n.shift_left(scale).subtract(&estimate.multiply(d, run)?);
    // Eight guard bits give less than one integer of error before taking
    // the floor. Check the exact remainder even after a correction.
    let (q, rem) = if rem.is_negative() {
        (estimate.subtract(&Integer::ONE), rem.add(d))
    } else if &rem >= d {
        (estimate.add(&Integer::ONE), rem.subtract(d))
    } else {
        return Ok(estimate);
    };
    if rem.is_negative() || &rem >= d {
        return super::fixed::quotient(n, d, scale, run);
    }
    Ok(q)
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
