//! Unsigned magnitudes as little-endian base-2^64 limbs.
//!
//! A magnitude is *normalized* when it has no leading (most significant)
//! zero limbs; zero is the empty vector. Every function here takes
//! normalized inputs and returns normalized outputs unless it says otherwise.
//!
//! Written for Aeneas: plain `while` loops over indices, `u128` for every
//! double-width intermediate, and no wrapping or overflowing operations.

mod addition;
mod bits;
mod division;
mod multiplication;
mod square_root;

pub(crate) use addition::{add, add_limb, subtract};
pub(crate) use bits::{any_bit_below, bit, trailing_zeros};
pub(crate) use division::{divide, divide_by_limb};
pub(crate) use multiplication::{multiply, multiply_add_limb, multiply_limb};
pub(crate) use square_root::floor_square_root;

use std::cmp::Ordering;

use verin_execution::{Interrupt, Run};

/// 2^64 as a double-width value.
pub(crate) const LIMB_BASE: u128 = 1 << 64;

/// Calls `run.check()` when there is a run to check.
///
/// Operations that cannot take a run (such as `Ord`) pass `None`.
pub(crate) fn checkpoint(run: Option<&Run>) -> Result<(), Interrupt> {
    match run {
        Some(run) => run.check(),
        None => Ok(()),
    }
}

/// `length` zero limbs.
pub(crate) fn zeroed(length: usize) -> Vec<u64> {
    vec![0; length]
}

/// Removes leading zero limbs.
pub(crate) fn trim(limbs: &mut Vec<u64>) {
    let mut length = limbs.len();
    while length > 0 && limbs[length - 1] == 0 {
        length -= 1;
    }
    if length < limbs.len() {
        // Shrinking `resize` truncates (and has an Aeneas model; `pop` does not).
        limbs.resize(length, 0);
    }
}

/// Whether an ordering is `Less` (a plain match, which Aeneas translates).
pub(crate) fn is_less(ordering: Ordering) -> bool {
    match ordering {
        Ordering::Less => true,
        Ordering::Equal | Ordering::Greater => false,
    }
}

/// Whether an ordering is `Equal` (a plain match, which Aeneas translates).
pub(crate) fn is_equal(ordering: Ordering) -> bool {
    match ordering {
        Ordering::Equal => true,
        Ordering::Less | Ordering::Greater => false,
    }
}

/// `|value|` as an unsigned value (also for `i64::MIN`).
pub(crate) fn magnitude_of_i64(value: i64) -> u64 {
    if value >= 0 {
        value as u64
    } else {
        (-(value as i128)) as u64
    }
}

/// `|value|` as an unsigned value (also for `i128::MIN`).
pub(crate) fn magnitude_of_i128(value: i128) -> u128 {
    if value >= 0 {
        value as u128
    } else {
        (-(value + 1)) as u128 + 1
    }
}

/// Copies `limbs[start..end]` into a new normalized magnitude.
pub(crate) fn copy_range(limbs: &[u64], start: usize, end: usize) -> Vec<u64> {
    let mut result = Vec::with_capacity(end - start);
    let mut index = start;
    while index < end {
        result.push(limbs[index]);
        index += 1;
    }
    trim(&mut result);
    result
}

pub(crate) fn compare(left: &[u64], right: &[u64]) -> Ordering {
    if left.len() != right.len() {
        return if left.len() < right.len() {
            Ordering::Less
        } else {
            Ordering::Greater
        };
    }
    let mut index = left.len();
    while index > 0 {
        index -= 1;
        if left[index] != right[index] {
            return if left[index] < right[index] {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
    }
    Ordering::Equal
}

/// Number of leading zero bits of a limb; 64 for zero.
pub(crate) fn leading_zero_bits(limb: u64) -> u32 {
    if limb == 0 {
        return 64;
    }
    let mut count = 0;
    let mut value = limb;
    let mut width = 32;
    while width > 0 {
        if value >> (64 - width) == 0 {
            count += width;
            value <<= width;
        }
        width /= 2;
    }
    count
}

/// Number of trailing zero bits of a limb; 64 for zero.
pub(crate) fn trailing_zero_bits(limb: u64) -> u32 {
    if limb == 0 {
        return 64;
    }
    let mut count = 0;
    let mut value = limb;
    while value & 1 == 0 {
        value >>= 1;
        count += 1;
    }
    count
}

/// Number of significant bits; 0 for zero.
pub(crate) fn bit_length(limbs: &[u64]) -> u64 {
    if limbs.is_empty() {
        return 0;
    }
    let top = limbs[limbs.len() - 1];
    64 * (limbs.len() as u64 - 1) + (64 - leading_zero_bits(top) as u64)
}

/// The magnitude shifted left by `bits` (any amount).
pub(crate) fn shift_left(limbs: &[u64], bits: u64) -> Vec<u64> {
    if limbs.is_empty() {
        return Vec::new();
    }
    let limb_shift = (bits / 64) as usize;
    let bit_shift = (bits % 64) as u32;
    let mut result = Vec::with_capacity(limbs.len() + limb_shift + 1);
    let mut index = 0;
    while index < limb_shift {
        result.push(0);
        index += 1;
    }
    if bit_shift == 0 {
        index = 0;
        while index < limbs.len() {
            result.push(limbs[index]);
            index += 1;
        }
        return result;
    }
    let mut carry: u64 = 0;
    index = 0;
    while index < limbs.len() {
        let limb = limbs[index];
        result.push((limb << bit_shift) | carry);
        carry = limb >> (64 - bit_shift);
        index += 1;
    }
    if carry != 0 {
        result.push(carry);
    }
    result
}

/// Low word of the magnitude shifted right by `bits`. Lehmer prefixes
/// and short rounded mantissas fit here without allocating a vector.
pub(crate) fn shifted_word(limbs: &[u64], bits: u64) -> u64 {
    let index = bits / 64;
    if index >= limbs.len() as u64 {
        return 0;
    }
    let index = index as usize;
    let shift = (bits % 64) as u32;
    let mut word = limbs[index] >> shift;
    if shift != 0 && index + 1 < limbs.len() {
        word |= limbs[index + 1] << (64 - shift);
    }
    word
}

/// The magnitude shifted right by `bits`, rounding toward zero.
pub(crate) fn shift_right(limbs: &[u64], bits: u64) -> Vec<u64> {
    let limb_shift = bits / 64;
    if limb_shift >= limbs.len() as u64 {
        return Vec::new();
    }
    let limb_shift = limb_shift as usize;
    let bit_shift = (bits % 64) as u32;
    let mut result = Vec::with_capacity(limbs.len() - limb_shift);
    let mut index = limb_shift;
    while index < limbs.len() {
        let mut limb = limbs[index] >> bit_shift;
        if bit_shift != 0 && index + 1 < limbs.len() {
            limb |= limbs[index + 1] << (64 - bit_shift);
        }
        result.push(limb);
        index += 1;
    }
    trim(&mut result);
    result
}

/// The magnitude of a `u128`.
pub(crate) fn from_u128(value: u128) -> Vec<u64> {
    let mut result = Vec::with_capacity(2);
    if value != 0 {
        result.push(value as u64);
        let high = (value >> 64) as u64;
        if high != 0 {
            result.push(high);
        }
    }
    result
}

/// The value of a magnitude of at most two limbs.
pub(crate) fn to_u128(limbs: &[u64]) -> Option<u128> {
    match limbs.len() {
        0 => Some(0),
        1 => Some(limbs[0] as u128),
        2 => Some(((limbs[1] as u128) << 64) | limbs[0] as u128),
        _ => None,
    }
}
