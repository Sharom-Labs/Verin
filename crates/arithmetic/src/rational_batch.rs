//! Normalize fractions that share a denominator. The scalar constructor
//! and its verified normalization remain the fallback for a small batch.

use verin_execution::Run;

use crate::{ArithmeticError, Integer, Rational, magnitude};

impl Rational {
    /// Reduce each `numerators[i] / denominator` to lowest terms.
    ///
    /// For a batch, compute `g = gcd(denominator, product of the nonzero
    /// numerators)` with the product taken modulo the denominator. Each
    /// numerator's gcd with the denominator divides `g`, and `g` itself
    /// divides the denominator. Thus per-entry gcds need only use `g`,
    /// which can be much smaller than the original denominator.
    pub fn with_common_denominator(
        numerators: Vec<Integer>,
        denominator: &Integer,
        run: &Run,
    ) -> Result<Vec<Rational>, ArithmeticError> {
        if denominator.is_zero() {
            return Err(ArithmeticError::DivisionByZero);
        }
        let magnitude = denominator.abs();
        if numerators.len() < 8 || magnitude.bit_length() < 192 {
            return scalar(numerators, denominator, run);
        }
        let common = product_gcd(&magnitude, &numerators, run)?;
        if common == magnitude {
            return scalar(numerators, denominator, run);
        }
        let negative = denominator.is_negative();
        if let Some(word) = common.to_i64().and_then(|n| u32::try_from(n).ok()) {
            return reduce_small_common(numerators, magnitude, word, negative, run);
        }
        numerators
            .into_iter()
            .map(|numerator| {
                if numerator.is_zero() {
                    return Ok(Rational::ZERO);
                }
                let divisor = numerator.gcd(&common, run)?;
                let (numerator, denominator) = if divisor == Integer::ONE {
                    (numerator, magnitude.clone())
                } else {
                    (
                        numerator.divide_exact(&divisor, run)?,
                        magnitude.divide_exact(&divisor, run)?,
                    )
                };
                let numerator = if negative {
                    numerator.negate()
                } else {
                    numerator
                };
                Ok(Rational::from_reduced_parts(numerator, denominator))
            })
            .collect()
    }
}

fn scalar(
    numerators: Vec<Integer>,
    denominator: &Integer,
    run: &Run,
) -> Result<Vec<Rational>, ArithmeticError> {
    numerators
        .into_iter()
        .map(|numerator| Rational::new(numerator, denominator.clone(), run))
        .collect()
}

/// gcd(d, product of the nonzero magnitudes) without constructing that
/// product. Handle powers of two by valuations and take a Montgomery
/// residue modulo the odd part. Every reduction multiplies by a unit
/// (a power of two), which leaves the gcd with the odd part unchanged.
fn product_gcd(
    denominator: &Integer,
    numerators: &[Integer],
    run: &Run,
) -> Result<Integer, ArithmeticError> {
    let limit = magnitude::trailing_zeros(&denominator.magnitude_limbs());
    let odd = denominator.shift_right_toward_zero(limit);
    let words = odd.magnitude_limbs();
    let mut twos = 0u64;
    let mut residue = vec![1];
    let negative_inverse = inverse_odd_word(words[0]).wrapping_neg();
    for numerator in numerators {
        run.check()?;
        if numerator.is_zero() {
            continue;
        }
        let numerator = numerator.magnitude_limbs();
        if twos < limit {
            twos = twos
                .saturating_add(magnitude::trailing_zeros(&numerator))
                .min(limit);
        }
        if odd == Integer::ONE || residue.is_empty() {
            if twos == limit {
                break;
            }
            continue;
        }
        // The multiplier need only be shorter than R, not reduced mod d.
        let reduced;
        let multiplier = if numerator.len() > words.len() {
            (_, reduced) = magnitude::divide(&numerator, &words, Some(run))?;
            &reduced[..]
        } else {
            &numerator[..]
        };
        let product = magnitude::multiply(&residue, multiplier, Some(run))?;
        residue = montgomery_reduce(product, &words, negative_inverse, run)?;
    }
    // If all numerators are zero, the empty product has gcd one.
    let odd_gcd = odd.gcd(&Integer::from_sign_and_limbs(false, residue), run)?;
    Ok(odd_gcd.shift_left(twos))
}

/// `0 <= value < d R`, `R = 2^(64 * limbs.len())`, `d` odd. Cancel
/// one word at a time by adding a multiple of d. The result of the
/// division by R is < 2d, so at most one subtraction is needed.
fn montgomery_reduce(
    mut value: Vec<u64>,
    limbs: &[u64],
    negative_inverse: u64,
    run: &Run,
) -> Result<Vec<u64>, ArithmeticError> {
    let n = limbs.len();
    value.resize(2 * n + 1, 0);
    let rows_per_check = 1 + 16_384 / n;
    for i in 0..n {
        if i.is_multiple_of(rows_per_check) {
            run.check()?;
        }
        let factor = u128::from(value[i].wrapping_mul(negative_inverse));
        let (low, high) = value[i..].split_at_mut(n);
        let mut carry = 0;
        for (slot, &d) in low.iter_mut().zip(limbs) {
            let sum = u128::from(*slot) + factor * u128::from(d) + carry;
            *slot = sum as u64;
            carry = sum >> 64;
        }
        debug_assert_eq!(low[0], 0);
        for slot in high {
            let sum = u128::from(*slot) + carry;
            *slot = sum as u64;
            carry = sum >> 64;
            if carry == 0 {
                break;
            }
        }
        debug_assert_eq!(carry, 0);
    }
    value.copy_within(n.., 0);
    value.truncate(n + 1);
    magnitude::trim(&mut value);
    if magnitude::compare(&value, limbs).is_lt() {
        Ok(value)
    } else {
        Ok(magnitude::subtract(&value, limbs))
    }
}

/// When the shared gcd fits a small word, one pass over the numerator's
/// limbs gives its gcd with that word. No long quotient is needed just to
/// find the remainder, and batches often reuse the same reduced denominator.
fn reduce_small_common(
    numerators: Vec<Integer>,
    denominator: Integer,
    common: u32,
    negative: bool,
    run: &Run,
) -> Result<Vec<Rational>, ArithmeticError> {
    let mut last_divisor = 1;
    let mut last_inverse = 1;
    let mut last_denominator = denominator.clone();
    numerators
        .into_iter()
        .map(|numerator| {
            run.check()?;
            if numerator.is_zero() {
                return Ok(Rational::ZERO);
            }
            let common = u64::from(common);
            let divisor = if common == 1 {
                1
            } else {
                let mut residue = 0;
                for &limb in numerator.magnitude_limbs().iter().rev() {
                    residue = ((residue << 32) | (limb >> 32)) % common;
                    residue = ((residue << 32) | u64::from(limb as u32)) % common;
                }
                let mut a = common;
                while residue != 0 {
                    (a, residue) = (residue, a % residue);
                }
                a
            };
            let (numerator, denominator) = if divisor == 1 {
                (numerator, denominator.clone())
            } else {
                if divisor != last_divisor {
                    last_divisor = divisor;
                    last_inverse = inverse_odd_word(divisor >> divisor.trailing_zeros());
                    last_denominator = exact_small_quotient(&denominator, divisor, last_inverse);
                }
                (
                    exact_small_quotient(&numerator, divisor, last_inverse),
                    last_denominator.clone(),
                )
            };
            Ok(Rational::from_reduced_parts(
                if negative {
                    numerator.negate()
                } else {
                    numerator
                },
                denominator,
            ))
        })
        .collect()
}

/// Exact division from low to high after removing the divisor's twos.
/// For the odd part `d`, each quotient word is determined by the current
/// dividend word minus the carry, multiplied by `d⁻¹` modulo 2^64.
fn exact_small_quotient(value: &Integer, divisor: u64, inverse: u64) -> Integer {
    let twos = divisor.trailing_zeros();
    let shifted = value.shift_right_toward_zero(u64::from(twos));
    let odd = divisor >> twos;
    if odd == 1 {
        return shifted;
    }
    let mut limbs = shifted.magnitude_limbs().into_owned();
    let mut carry = 0u64;
    for limb in &mut limbs {
        let digit = limb.wrapping_sub(carry).wrapping_mul(inverse);
        let product = u128::from(digit) * u128::from(odd) + u128::from(carry);
        debug_assert_eq!(product as u64, *limb);
        *limb = digit;
        carry = (product >> 64) as u64;
    }
    debug_assert_eq!(carry, 0);
    Integer::from_sign_and_limbs(value.is_negative(), limbs)
}

/// Newton doubling modulo 2^64, starting with the inverse modulo 2.
fn inverse_odd_word(word: u64) -> u64 {
    let mut inverse = 1u64;
    for _ in 0..6 {
        inverse = inverse.wrapping_mul(2u64.wrapping_sub(word.wrapping_mul(inverse)));
    }
    inverse
}
