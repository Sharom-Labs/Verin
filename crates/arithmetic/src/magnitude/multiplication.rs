use cedar_execution::{Interrupt, Run};

use super::{add, checkpoint, copy_range, subtract, trim, zeroed};

/// Below this many limbs in the shorter operand, schoolbook multiplication
/// is faster than Karatsuba.
const KARATSUBA_THRESHOLD: usize = 32;

/// Roughly how many limb products run between two cancellation checks.
const PRODUCTS_PER_CHECK: usize = 16384;

/// `left * right`, checking `run` between rows of limb products.
pub(crate) fn multiply(
    left: &[u64],
    right: &[u64],
    run: Option<&Run>,
) -> Result<Vec<u64>, Interrupt> {
    if left.is_empty() || right.is_empty() {
        return Ok(Vec::new());
    }
    let (long, short) = if left.len() >= right.len() {
        (left, right)
    } else {
        (right, left)
    };
    if short.len() == 1 {
        return Ok(multiply_limb(long, short[0]));
    }
    if short.len() < KARATSUBA_THRESHOLD {
        return schoolbook(long, short, run);
    }
    if 2 * short.len() <= long.len() {
        return unbalanced(long, short, run);
    }
    karatsuba(long, short, run)
}

/// One pass over a borrowed magnitude, with space for the final carry.
pub(crate) fn multiply_limb(limbs: &[u64], factor: u64) -> Vec<u64> {
    if factor == 0 {
        return Vec::new();
    }
    let mut result = Vec::with_capacity(limbs.len() + 1);
    let mut carry: u128 = 0;
    let mut index = 0;
    while index < limbs.len() {
        let product = limbs[index] as u128 * factor as u128 + carry;
        result.push(product as u64);
        carry = product >> 64;
        index += 1;
    }
    if carry != 0 {
        result.push(carry as u64);
    }
    trim(&mut result);
    result
}

/// Multiplies `limbs` by `factor` and adds `addend`, in place.
pub(crate) fn multiply_add_limb(limbs: &mut Vec<u64>, factor: u64, addend: u64) {
    let mut carry: u128 = addend as u128;
    let mut index = 0;
    while index < limbs.len() {
        let product = limbs[index] as u128 * factor as u128 + carry;
        limbs[index] = product as u64;
        carry = product >> 64;
        index += 1;
    }
    if carry != 0 {
        limbs.push(carry as u64);
    }
    trim(limbs);
}

/// Schoolbook multiplication: one row of `long.len()` products per limb of
/// `short`.
fn schoolbook(long: &[u64], short: &[u64], run: Option<&Run>) -> Result<Vec<u64>, Interrupt> {
    let rows_per_check = 1 + PRODUCTS_PER_CHECK / long.len();
    let mut result = zeroed(long.len() + short.len());
    let mut row = 0;
    while row < short.len() {
        if row.is_multiple_of(rows_per_check) {
            checkpoint(run)?;
        }
        let factor = short[row] as u128;
        let mut carry: u128 = 0;
        let mut column = 0;
        while column < long.len() {
            // At most (2^64 - 1)^2 + 2 (2^64 - 1) = 2^128 - 1: no overflow.
            let product = long[column] as u128 * factor + result[row + column] as u128 + carry;
            result[row + column] = product as u64;
            carry = product >> 64;
            column += 1;
        }
        result[row + long.len()] = carry as u64;
        row += 1;
    }
    trim(&mut result);
    Ok(result)
}

/// Splits the longer operand into pieces as long as the shorter one.
fn unbalanced(long: &[u64], short: &[u64], run: Option<&Run>) -> Result<Vec<u64>, Interrupt> {
    let mut result = zeroed(long.len() + short.len());
    add_pieces_from(long, short, run, &mut result, 0)?;
    trim(&mut result);
    Ok(result)
}

/// Adds the products of `short` with the pieces of `long` from `start` on.
///
/// Recursion rather than a loop: this is mutually recursive with
/// `multiply`, and Aeneas's Lean backend cannot yet prove a loop inside a
/// recursive group monotone.
fn add_pieces_from(
    long: &[u64],
    short: &[u64],
    run: Option<&Run>,
    result: &mut Vec<u64>,
    start: usize,
) -> Result<(), Interrupt> {
    if start >= long.len() {
        return Ok(());
    }
    checkpoint(run)?;
    let mut end = start + short.len();
    if end > long.len() {
        end = long.len();
    }
    let piece = copy_range(long, start, end);
    let product = multiply(&piece, short, run)?;
    add_into(result, &product, start);
    add_pieces_from(long, short, run, result, end)
}

/// Karatsuba on operands of similar length (`2 * short.len() > long.len()`).
fn karatsuba(long: &[u64], short: &[u64], run: Option<&Run>) -> Result<Vec<u64>, Interrupt> {
    checkpoint(run)?;
    let half = long.len() / 2;
    let long_low = copy_range(long, 0, half);
    let long_high = copy_range(long, half, long.len());
    let short_low = copy_range(short, 0, half);
    let short_high = copy_range(short, half, short.len());

    let low = multiply(&long_low, &short_low, run)?;
    let high = multiply(&long_high, &short_high, run)?;
    let long_sum = add(&long_low, &long_high);
    let short_sum = add(&short_low, &short_high);
    let middle_full = multiply(&long_sum, &short_sum, run)?;
    // (a0 + a1)(b0 + b1) - a0 b0 - a1 b1 = a0 b1 + a1 b0 >= 0.
    let middle = subtract(&subtract(&middle_full, &low), &high);

    let mut result = zeroed(long.len() + short.len());
    add_into(&mut result, &low, 0);
    add_into(&mut result, &middle, half);
    add_into(&mut result, &high, 2 * half);
    trim(&mut result);
    Ok(result)
}

/// Adds `value * 2^(64 offset)` into `result`, which must be long enough to
/// hold the sum except for a final carry (which is pushed).
fn add_into(result: &mut Vec<u64>, value: &[u64], offset: usize) {
    let mut carry: u128 = 0;
    let mut index = 0;
    while index < value.len() || carry != 0 {
        let position = offset + index;
        if position == result.len() {
            result.push(0);
        }
        let mut sum = result[position] as u128 + carry;
        if index < value.len() {
            sum += value[index] as u128;
        }
        result[position] = sum as u64;
        carry = sum >> 64;
        index += 1;
    }
}
