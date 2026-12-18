//! Small helpers over the public `Integer` interface.

use verin_arithmetic::{ArithmeticError, Integer};
use verin_execution::{Interrupt, Run};

/// Floor division by a divisor the caller knows is nonzero.
pub(crate) fn divide_floor(
    dividend: &Integer,
    divisor: &Integer,
    run: &Run,
) -> Result<(Integer, Integer), Interrupt> {
    match dividend.divide_floor(divisor, run) {
        Ok(pair) => Ok(pair),
        Err(ArithmeticError::Interrupted(interrupt)) => Err(interrupt),
        // Callers never pass zero, the only other failure.
        Err(_) => Ok((Integer::ZERO, dividend.clone())),
    }
}

/// `value mod modulus` in `0..modulus` for a positive modulus.
pub(crate) fn modulo(value: &Integer, modulus: &Integer, run: &Run) -> Result<Integer, Interrupt> {
    let (_, remainder) = divide_floor(value, modulus, run)?;
    Ok(remainder)
}

/// `(left * right) mod modulus` for a positive modulus.
pub(crate) fn multiply_modulo(
    left: &Integer,
    right: &Integer,
    modulus: &Integer,
    run: &Run,
) -> Result<Integer, Interrupt> {
    modulo(&left.multiply(right, run)?, modulus, run)
}

/// `2^exponent`.
pub(crate) fn power_of_two(exponent: u64) -> Integer {
    let limb_count = (exponent / 64) as usize + 1;
    let mut limbs = vec![0u64; limb_count];
    limbs[limb_count - 1] = 1u64 << (exponent % 64);
    Integer::from_sign_and_limbs(false, limbs)
}

/// Bit `position` of `|value|`.
pub(crate) fn magnitude_bit(value: &Integer, position: u64) -> bool {
    let limbs = value.magnitude_limbs();
    let index = (position / 64) as usize;
    if index >= limbs.len() {
        return false;
    }
    (limbs[index] >> (position % 64)) & 1 == 1
}

pub(crate) fn is_even(value: &Integer) -> bool {
    !magnitude_bit(value, 0)
}

/// `|value| / 2^bits`, rounded toward zero, with the sign of `value`.
pub(crate) fn shift_right(value: &Integer, bits: u64) -> Integer {
    let limbs = value.magnitude_limbs();
    let limb_shift = (bits / 64) as usize;
    let bit_shift = (bits % 64) as u32;
    if limb_shift >= limbs.len() {
        return Integer::ZERO;
    }
    let mut result = Vec::with_capacity(limbs.len() - limb_shift);
    let mut index = limb_shift;
    while index < limbs.len() {
        let low = limbs[index] >> bit_shift;
        let high = if bit_shift > 0 && index + 1 < limbs.len() {
            limbs[index + 1] << (64 - bit_shift)
        } else {
            0
        };
        result.push(low | high);
        index += 1;
    }
    Integer::from_sign_and_limbs(value.is_negative(), result)
}

/// The number of trailing zero bits of a nonzero value.
pub(crate) fn trailing_zero_bits(value: &Integer) -> u64 {
    let limbs = value.magnitude_limbs();
    let mut index = 0;
    while index < limbs.len() && limbs[index] == 0 {
        index += 1;
    }
    if index == limbs.len() {
        return 0;
    }
    index as u64 * 64 + limbs[index].trailing_zeros() as u64
}

/// `value` as a `u64` when it is non-negative and fits.
pub(crate) fn to_u64(value: &Integer) -> Option<u64> {
    if value.is_negative() {
        return None;
    }
    let limbs = value.magnitude_limbs();
    match limbs.len() {
        0 => Some(0),
        1 => Some(limbs[0]),
        _ => None,
    }
}
