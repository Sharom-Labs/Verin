//! Integer roots and perfect powers.

use std::cmp::Ordering;

use verin_arithmetic::Integer;
use verin_execution::{Interrupt, Run};

use crate::NumberTheoryError;
use crate::integers::{self, power_of_two};
use crate::sieve::primes_up_to;

/// `floor(sqrt(n))`.
pub fn square_root_u64(n: u64) -> u64 {
    root_u64(n, 1 + 1)
}

/// `floor(sqrt(n))` and whether it is exact.
pub fn integer_square_root(n: &Integer, run: &Run) -> Result<(Integer, bool), NumberTheoryError> {
    if n.is_negative() {
        return Err(NumberTheoryError::EvenRootOfNegative);
    }
    Ok(square_root_of_non_negative(n, run)?)
}

/// Newton's iteration from above: `x ← (x + n / x) / 2` decreases strictly
/// until it reaches `floor(sqrt(n))`.
pub(crate) fn square_root_of_non_negative(
    n: &Integer,
    run: &Run,
) -> Result<(Integer, bool), Interrupt> {
    if let Some(small) = integers::to_u64(n) {
        let root = square_root_u64(small);
        let exact = root as u128 * root as u128 == small as u128;
        return Ok((Integer::from_u64(root), exact));
    }
    let mut current = power_of_two(n.bit_length().div_ceil(2));
    loop {
        run.check()?;
        let (quotient, _) = integers::divide_floor(n, &current, run)?;
        let next = integers::shift_right(&current.add(&quotient), 1);
        if next >= current {
            break;
        }
        current = next;
    }
    let exact = &current.multiply(&current, run)? == n;
    Ok((current, exact))
}

/// The `index`-th root of `n` rounded toward zero, and whether it is exact.
/// Negative `n` needs an odd index.
pub fn integer_root(
    n: &Integer,
    index: u32,
    run: &Run,
) -> Result<(Integer, bool), NumberTheoryError> {
    if index == 0 {
        return Err(NumberTheoryError::ZeroRootIndex);
    }
    if n.is_negative() && index.is_multiple_of(2) {
        return Err(NumberTheoryError::EvenRootOfNegative);
    }
    if index == 1 {
        return Ok((n.clone(), true));
    }
    let (root, exact) = root_of_magnitude(&n.abs(), index, run)?;
    if n.is_negative() {
        Ok((root.negate(), exact))
    } else {
        Ok((root, exact))
    }
}

/// `floor(n^(1/index))` for `n ≥ 0` and `index ≥ 2`, by Newton's iteration
/// from above: `x ← ((index - 1) x + n / x^(index - 1)) / index`.
fn root_of_magnitude(n: &Integer, index: u32, run: &Run) -> Result<(Integer, bool), Interrupt> {
    if let Some(small) = integers::to_u64(n) {
        let root = root_u64(small, index);
        let exact = compare_power_u64(root, index, small) == Ordering::Equal;
        return Ok((Integer::from_u64(root), exact));
    }
    // n < 2^index, so the root is 1, and n > 1. The iteration below would
    // build 2^(index - 1) to find that.
    if u64::from(index) >= n.bit_length() {
        return Ok((Integer::ONE, false));
    }
    let index_integer = Integer::from_u64(index as u64);
    let index_minus_one = Integer::from_u64(index as u64 - 1);
    let mut current = power_of_two(n.bit_length().div_ceil(index as u64));
    loop {
        run.check()?;
        let power = current.power(index - 1, run)?;
        let (quotient, _) = integers::divide_floor(n, &power, run)?;
        let sum = index_minus_one.multiply(&current, run)?.add(&quotient);
        let (next, _) = integers::divide_floor(&sum, &index_integer, run)?;
        if next >= current {
            break;
        }
        current = next;
    }
    let exact = &current.power(index, run)? == n;
    Ok((current, exact))
}

/// `floor(n^(1/index))` for `index ≥ 2`, by bisection.
fn root_u64(n: u64, index: u32) -> u64 {
    if n < 2 {
        return n;
    }
    let bits = 64 - n.leading_zeros();
    // root < 2^ceil(bits / index)
    let mut low: u64 = 1;
    let mut high: u64 = 1u64 << bits.div_ceil(index);
    // Invariant: low^index ≤ n < high^index.
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if compare_power_u64(middle, index, n) == Ordering::Greater {
            high = middle;
        } else {
            low = middle;
        }
    }
    low
}

/// Compares `base^exponent` with `bound` without overflowing.
fn compare_power_u64(base: u64, exponent: u32, bound: u64) -> Ordering {
    // The powers of 0 and 1 never pass the bound, so the loop below would
    // take every one of its steps.
    if base <= 1 && exponent > 0 {
        return base.cmp(&bound);
    }
    let mut power: u128 = 1;
    let mut step = 0;
    while step < exponent {
        power *= base as u128;
        if power > bound as u128 {
            return Ordering::Greater;
        }
        step += 1;
    }
    (power as u64).cmp(&bound)
}

/// The largest `exponent ≥ 2` and its `base` with `base^exponent = n`, or
/// `None` when there is none. 0, 1, and -1 are powers to every exponent, so
/// they give `None`; a negative `n` takes odd exponents and a negative base.
pub fn perfect_power(n: &Integer, run: &Run) -> Result<Option<(Integer, u32)>, Interrupt> {
    let mut base = n.abs();
    if base.bit_length() <= 1 {
        return Ok(None);
    }
    let primes = primes_up_to(base.bit_length(), run)?;
    let mut exponent: u32 = 1;
    let mut index = 0;
    while index < primes.len() && primes[index] <= base.bit_length() {
        let prime = primes[index] as u32;
        if n.is_negative() && prime == 2 {
            index += 1;
            continue;
        }
        let (root, exact) = root_of_magnitude(&base, prime, run)?;
        if exact {
            base = root;
            exponent *= prime;
        } else {
            index += 1;
        }
    }
    if exponent == 1 {
        return Ok(None);
    }
    Ok(Some((
        if n.is_negative() { base.negate() } else { base },
        exponent,
    )))
}

/// The largest `exponent ≥ 2` and its `base` with `base^exponent = n`, or
/// `None` (also for 0 and 1).
pub fn perfect_power_u64(n: u64) -> Option<(u64, u32)> {
    if n < 2 {
        return None;
    }
    let mut base = n;
    let mut exponent: u32 = 1;
    let mut prime: u32 = 2;
    while prime < 64 - base.leading_zeros() + 1 {
        let root = root_u64(base, prime);
        if compare_power_u64(root, prime, base) == Ordering::Equal {
            base = root;
            exponent *= prime;
        } else {
            prime = next_prime_u32(prime);
        }
    }
    if exponent == 1 {
        None
    } else {
        Some((base, exponent))
    }
}

fn next_prime_u32(prime: u32) -> u32 {
    let mut candidate = prime + 1;
    while !crate::is_prime_u64(candidate as u64) {
        candidate += 1;
    }
    candidate
}
