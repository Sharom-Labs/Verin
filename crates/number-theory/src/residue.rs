//! Remainders of arbitrary integers by machine-word moduli.

use verin_arithmetic::Integer;

/// `value mod modulus` in `0..modulus`, for a nonzero modulus (the result
/// is non-negative even when `value` is negative). Linear in the size of
/// `value`, so it needs no cancellation checks.
///
/// # Panics
/// When `modulus` is zero.
pub fn remainder_u64(value: &Integer, modulus: u64) -> u64 {
    assert!(modulus != 0, "remainder by zero");
    // magnitude_limbs would allocate an owned vector for an inline integer.
    if let Some(small) = value.to_i64() {
        let magnitude = if small < 0 {
            -(small as i128) as u64
        } else {
            small as u64
        };
        let remainder = magnitude % modulus;
        return if small < 0 && remainder != 0 {
            modulus - remainder
        } else {
            remainder
        };
    }
    let limbs = value.magnitude_limbs();
    let modulus_wide = modulus as u128;
    let mut remainder: u128 = 0;
    let mut index = limbs.len();
    while index > 0 {
        index -= 1;
        remainder = ((remainder << 64) | limbs[index] as u128) % modulus_wide;
    }
    let remainder = remainder as u64;
    if value.is_negative() && remainder != 0 {
        modulus - remainder
    } else {
        remainder
    }
}
