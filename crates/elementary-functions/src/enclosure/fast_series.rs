//! Rectangular splitting for atan and atanh at a reduced fixed-point value.
//! Each block uses the same short table of powers; evaluating the outer
//! polynomial needs one full multiplication per block, not per term.

use verin_arithmetic::{ArithmeticError, Integer};
use verin_execution::Run;

use super::fixed::{Result, bits, power_of_two, shift_right};

/// `atan(x)` (alternating) or `atanh(x)` within the returned count of
/// fixed-point units. Requires `|x| < 1/2`.
pub(super) fn odd(x: &Integer, scale: u64, alternating: bool, run: &Run) -> Result<(Integer, u64)> {
    if x.is_zero() {
        return Ok((Integer::ZERO, 0));
    }
    let size = scale
        .checked_sub(bits(x))
        .filter(|size| *size >= 1)
        .ok_or(ArithmeticError::NotDetermined)?;
    // Tail <= 2|x|^(2n+1), so size*(2n+1) >= scale+1 suffices.
    let terms = (scale + 1).div_ceil(size).div_ceil(2);
    // Dividing by one limb is far cheaper than a full multiplication.
    let block = terms.isqrt().div_ceil(2).max(1);
    let square = shift_right(&x.multiply(x, run)?, scale);
    let mut powers = vec![power_of_two(scale)];
    for i in 0..block as usize {
        powers.push(shift_right(&powers[i].multiply(&square, run)?, scale));
    }
    let mut sum = Integer::ZERO;
    for start in (0..terms.div_ceil(block)).rev().map(|i| i * block) {
        run.check()?;
        let mut accum = Integer::ZERO;
        for j in 0..block.min(terms - start) {
            let degree = start + j;
            // The working precision is capped at 2^20, so every
            // denominator here is a short positive integer.
            let term = super::fast_quotient::short(&powers[j as usize], (2 * degree + 1) as u32);
            accum = if alternating && degree % 2 == 1 {
                accum.subtract(&term)
            } else {
                accum.add(&term)
            };
        }
        sum = accum.add(&shift_right(
            &sum.multiply(&powers[block as usize], run)?,
            scale,
        ));
    }
    let value = shift_right(&sum.multiply(x, run)?, scale);
    // Power errors obey e' <= e/4 + 2 < 3. Each inner term therefore
    // loses at most 4 units, and a block at most 4b. The exact outer Horner
    // accumulator is bounded by 4/3 in absolute value, so its error
    // propagates as h' <= h/4 + 4b + 3*(4/3) + 1. Bound it by 8b+10,
    // then allow for the final product, rounding, and series tail.
    Ok((value, 8 * block + 12))
}
