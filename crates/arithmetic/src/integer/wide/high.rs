//! Fixed-grid products bounded from below in magnitude.

use verin_execution::{Interrupt, Run};

use super::{Integer, shr};

// The full product has less overhead below this crossover. Keep a whole
// guard limb so pruning contributes far less than one output-grid unit.
const CUTOFF: usize = 96;

pub(super) fn multiply(
    a: &Integer,
    b: &Integer,
    bits: u64,
    run: &Run,
) -> Result<Integer, Interrupt> {
    let mut aw = [0];
    let mut bw = [0];
    let (left, right) = (a.words(&mut aw), b.words(&mut bw));
    // The cap is far above any enclosure grid and makes the guard-cell
    // loss less than 2^-29 of an output unit on every supported platform.
    let limbs = (bits / 64).saturating_sub(1).min(u64::from(u32::MAX)) as usize;
    if limbs < CUTOFF
        || limbs > left.len().min(right.len())
        || left.len().max(right.len()) > limbs.saturating_mul(2)
        || Integer::prefers_native_product(
            left.len().min(right.len()),
            left.len().max(right.len()),
            run,
        )
    {
        return Ok(shr(&super::multiply(a, b, run)?, bits));
    }
    let high = upper(left, right, limbs, run)?;
    let out = shr(&high, bits - (limbs as u64) * 64);
    Ok(if a.is_negative() != b.is_negative() {
        out.negate()
    } else {
        out
    })
}

fn product(a: &[u64], b: &[u64], run: &Run) -> Result<Integer, Interrupt> {
    let a = Integer::from_sign_and_limbs(false, a.to_vec());
    let b = Integer::from_sign_and_limbs(false, b.to_vec());
    super::multiply(&a, &b, run)
}

fn upper(a: &[u64], b: &[u64], drop: usize, run: &Run) -> Result<Integer, Interrupt> {
    // Each terminal or internal node loses fewer than four units on its
    // grid. Both recursive edges return directly in the parent's units,
    // and the leaves consume disjoint portions of the original drop. The total
    // loss is < 8*drop guard cells, smaller than one output unit.
    if drop < CUTOFF {
        return Ok(shr(&product(a, b, run)?, 64 * drop as u64));
    }
    run.check()?;
    let low = drop / 3;
    let middle = drop - 2 * low;
    let (al, ah) = a.split_at(low);
    let (bl, bh) = b.split_at(low);
    // In base B=2^64, discard al*bl/B^drop (<1). Each cross
    // term is divided by B^(drop-low); skipping its first `middle`
    // high-operand limbs loses <1. The high-high floor loses <1.
    let high = shr(&product(ah, bh, run)?, 64 * middle as u64);
    let left = upper(&ah[middle..], bl, low, run)?;
    let right = upper(al, &bh[middle..], low, run)?;
    Ok(high.add(&left).add(&right))
}
