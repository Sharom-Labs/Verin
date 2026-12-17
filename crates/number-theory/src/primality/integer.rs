//! Baillie–PSW probable-prime test for arbitrary integers.

use cedar_arithmetic::Integer;
use cedar_execution::{Interrupt, Run};

use super::lucas::strong_lucas_probable_prime;
use super::{Primality, SMALL_PRIMES, is_prime_u64};
use crate::integers::{self, to_u64};
use crate::residue::remainder_u64;
use crate::roots::square_root_of_non_negative;

/// Primality of `n`, deterministic below 2^64 and Baillie–PSW above.
///
/// - Below 2^64 the answer is exact: [`Primality::Prime`] or
///   [`Primality::NotPrime`] (see [`is_prime_u64`]).
/// - Above, [`Primality::NotPrime`] is always correct: a small factor, a
///   failed strong test, or a square proves it. Otherwise the answer is
///   [`Primality::ProbablePrime`]: `n` passed the strong test to base 2 and
///   the strong Lucas test with Selfridge's parameters. No composite passing
///   both is known, and none exists below 2^64 (Gilchrist's check of
///   Feitsma's base-2 pseudoprime list), but there is no proven bound beyond.
///   Proving primality is left to a primality certificate (Pratt or ECPP),
///   checked separately.
///
/// Numbers below 2, including every negative number, are not prime (the
/// convention of Lean's `Nat.Prime` on the natural numbers).
pub fn primality(n: &Integer, run: &Run) -> Result<Primality, Interrupt> {
    if n.signum() <= 0 {
        return Ok(Primality::NotPrime);
    }
    if let Some(small) = to_u64(n) {
        return Ok(if is_prime_u64(small) {
            Primality::Prime
        } else {
            Primality::NotPrime
        });
    }
    let mut index = 0;
    while index < SMALL_PRIMES.len() {
        if remainder_u64(n, SMALL_PRIMES[index]) == 0 {
            return Ok(Primality::NotPrime);
        }
        index += 1;
    }
    if !strong_probable_prime(n, &Integer::from_i64(2), run)? {
        return Ok(Primality::NotPrime);
    }
    // The Lucas parameter search never ends for squares.
    let (_, exact) = square_root_of_non_negative(n, run)?;
    if exact {
        return Ok(Primality::NotPrime);
    }
    if !strong_lucas_probable_prime(n, run)? {
        return Ok(Primality::NotPrime);
    }
    Ok(Primality::ProbablePrime)
}

/// The strong probable-prime test to `base` for odd `n > 2`.
fn strong_probable_prime(n: &Integer, base: &Integer, run: &Run) -> Result<bool, Interrupt> {
    let n_minus_one = n.subtract(&Integer::ONE);
    let twos = integers::trailing_zero_bits(&n_minus_one);
    let exponent = integers::shift_right(&n_minus_one, twos);
    let mut value = power_modulo(base, &exponent, n, run)?;
    if value == Integer::ONE || value == n_minus_one {
        return Ok(true);
    }
    let mut step = 1;
    while step < twos {
        value = integers::multiply_modulo(&value, &value, n, run)?;
        if value == n_minus_one {
            return Ok(true);
        }
        if value == Integer::ONE {
            return Ok(false);
        }
        step += 1;
    }
    Ok(false)
}

/// `base^exponent mod modulus` for a non-negative exponent and a modulus
/// above 1, by left-to-right binary powering.
pub(crate) fn power_modulo(
    base: &Integer,
    exponent: &Integer,
    modulus: &Integer,
    run: &Run,
) -> Result<Integer, Interrupt> {
    let base = integers::modulo(base, modulus, run)?;
    let mut result = Integer::ONE;
    let mut bit = exponent.bit_length();
    while bit > 0 {
        bit -= 1;
        run.check()?;
        result = integers::multiply_modulo(&result, &result, modulus, run)?;
        if integers::magnitude_bit(exponent, bit) {
            result = integers::multiply_modulo(&result, &base, modulus, run)?;
        }
    }
    Ok(result)
}
