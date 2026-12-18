//! Multiplication by Kronecker substitution: evaluate both factors at
//! B = 2^(64 k), multiply the two integers (Karatsuba in the arithmetic
//! layer), and read the product's coefficients back as signed base-B digits.

use verin_arithmetic::Integer;
use verin_execution::{Interrupt, Run};

/// The product of two nonempty coefficient lists, not normalized.
pub(super) fn multiply(
    left: &[Integer],
    right: &[Integer],
    run: &Run,
) -> Result<Vec<Integer>, Interrupt> {
    if left.is_empty() || right.is_empty() {
        return Ok(Vec::new());
    }
    // Each product coefficient is a sum of at most min(n, m) products, so
    // |c| < 2^(bits_left + bits_right + bits(min)); one more bit for the
    // sign of the digit keeps |c| < B / 2.
    let shorter = left.len().min(right.len()) as u64;
    let count_bits = 64 - shorter.leading_zeros() as u64;
    let bits = maximum_bits(left) + maximum_bits(right) + count_bits + 1;
    let slot = bits.div_ceil(64) as usize;
    let left_value = pack(left, slot);
    let right_value = pack(right, slot);
    run.check()?;
    let product = left_value.multiply(&right_value, run)?;
    run.check()?;
    Ok(unpack(&product, slot, left.len() + right.len() - 1))
}

fn maximum_bits(coefficients: &[Integer]) -> u64 {
    let mut bits = 0;
    let mut index = 0;
    while index < coefficients.len() {
        bits = bits.max(coefficients[index].bit_length());
        index += 1;
    }
    bits
}

/// `Σ c_i B^i` with B = 2^(64 slot): the positive and negative parts each
/// pack without overlap, then one subtraction combines them.
fn pack(coefficients: &[Integer], slot: usize) -> Integer {
    let mut positive = vec![0u64; coefficients.len() * slot];
    let mut negative = vec![0u64; coefficients.len() * slot];
    let mut index = 0;
    while index < coefficients.len() {
        let limbs = coefficients[index].magnitude_limbs().into_owned();
        if coefficients[index].is_negative() {
            copy_limbs(&mut negative, index * slot, &limbs);
        } else {
            copy_limbs(&mut positive, index * slot, &limbs);
        }
        index += 1;
    }
    Integer::from_sign_and_limbs(false, positive)
        .subtract(&Integer::from_sign_and_limbs(false, negative))
}

/// `target[offset + i] = limbs[i]` for every `i`.
fn copy_limbs(target: &mut [u64], offset: usize, limbs: &[u64]) {
    let mut index = 0;
    while index < limbs.len() {
        target[offset + index] = limbs[index];
        index += 1;
    }
}

/// The signed base-B digits of `value`, `count` of them.
fn unpack(value: &Integer, slot: usize, count: usize) -> Vec<Integer> {
    let negative = value.is_negative();
    let limbs = value.magnitude_limbs().into_owned();
    let mut result = Vec::with_capacity(count);
    let mut carry = false;
    let mut index = 0;
    while index < count {
        // The slot's digit plus the carry from the slot below.
        let mut digit = vec![0u64; slot];
        let mut limb = 0;
        while limb < slot {
            let position = index * slot + limb;
            if position < limbs.len() {
                digit[limb] = limbs[position];
            }
            limb += 1;
        }
        // B - 1 plus a carry is B: the digit 0, carrying one again.
        let wrapped = carry && increment(&mut digit);
        // A digit of B/2 or more stands for digit - B, carrying one.
        let top_bit_set = digit[slot - 1] >> 63 == 1;
        let coefficient = if wrapped {
            Integer::ZERO
        } else if top_bit_set {
            carry = true;
            negate_in_place(&mut digit);
            Integer::from_sign_and_limbs(!negative, digit)
        } else {
            carry = false;
            Integer::from_sign_and_limbs(negative, digit)
        };
        result.push(coefficient);
        index += 1;
    }
    result
}

/// Adds one in place; `true` when it wrapped around to zero.
fn increment(limbs: &mut [u64]) -> bool {
    let mut index = 0;
    while index < limbs.len() {
        let (sum, overflow) = limbs[index].overflowing_add(1);
        limbs[index] = sum;
        if !overflow {
            return false;
        }
        index += 1;
    }
    true
}

/// Two's complement negation: B - value.
fn negate_in_place(limbs: &mut [u64]) {
    let mut index = 0;
    while index < limbs.len() {
        limbs[index] = !limbs[index];
        index += 1;
    }
    increment(limbs);
}
