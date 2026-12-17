//! Single bits of magnitudes.

use super::trailing_zero_bits;

/// Bit `position` (0 is the least significant).
pub(crate) fn bit(limbs: &[u64], position: u64) -> bool {
    let limb_index = position / 64;
    if limb_index >= limbs.len() as u64 {
        return false;
    }
    (limbs[limb_index as usize] >> (position % 64)) & 1 == 1
}

/// Whether any bit below `position` is set.
pub(crate) fn any_bit_below(limbs: &[u64], position: u64) -> bool {
    let full_limbs = position / 64;
    let mut index: u64 = 0;
    while index < full_limbs && index < limbs.len() as u64 {
        if limbs[index as usize] != 0 {
            return true;
        }
        index += 1;
    }
    if full_limbs >= limbs.len() as u64 {
        return false;
    }
    let remaining = position % 64;
    if remaining == 0 {
        return false;
    }
    let mask = (1u64 << remaining) - 1;
    limbs[full_limbs as usize] & mask != 0
}

/// Number of trailing zero bits of a nonzero magnitude; 0 for zero.
pub(crate) fn trailing_zeros(limbs: &[u64]) -> u64 {
    let mut index = 0;
    while index < limbs.len() {
        if limbs[index] != 0 {
            return 64 * index as u64 + trailing_zero_bits(limbs[index]) as u64;
        }
        index += 1;
    }
    0
}
