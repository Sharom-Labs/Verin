//! Greatest common divisors: binary gcd on one or two limbs, Lehmer's
//! algorithm (The Art of Computer Programming, volume 2, section 4.5.2,
//! algorithm L) above that.

use cedar_execution::{Interrupt, Run};

use super::{Integer, Representation};
use crate::magnitude;

impl Integer {
    /// Non-negative greatest common divisor; gcd(0, 0) is 0.
    pub fn gcd(&self, other: &Integer, run: &Run) -> Result<Integer, Interrupt> {
        if let (Representation::Small(left), Representation::Small(right)) =
            (&self.representation, &other.representation)
        {
            let value = binary_gcd(
                magnitude::magnitude_of_i64(*left) as u128,
                magnitude::magnitude_of_i64(*right) as u128,
            );
            return Ok(Integer::from_sign_magnitude(
                false,
                magnitude::from_u128(value),
            ));
        }
        let value = gcd_magnitudes(self.magnitude(), other.magnitude(), run)?;
        Ok(Integer::from_sign_magnitude(false, value))
    }
}

fn gcd_magnitudes(left: Vec<u64>, right: Vec<u64>, run: &Run) -> Result<Vec<u64>, Interrupt> {
    let (mut larger, mut smaller) = if magnitude::is_less(magnitude::compare(&left, &right)) {
        (right, left)
    } else {
        (left, right)
    };
    loop {
        if smaller.is_empty() {
            return Ok(larger);
        }
        if larger.len() <= 2 {
            let larger_value = magnitude::to_u128(&larger).unwrap_or(0);
            let smaller_value = magnitude::to_u128(&smaller).unwrap_or(0);
            return Ok(magnitude::from_u128(binary_gcd(
                larger_value,
                smaller_value,
            )));
        }
        run.check()?;
        let mut stepped = false;
        if smaller.len() == larger.len()
            && let Some((next_larger, next_smaller)) = lehmer_step(&larger, &smaller)
        {
            larger = next_larger;
            smaller = next_smaller;
            stepped = true;
        }
        if !stepped {
            let (_, remainder) = magnitude::divide(&larger, &smaller, Some(run))?;
            larger = smaller;
            smaller = remainder;
        }
    }
}

/// Runs Euclid's algorithm on the leading 63 bits of both values and applies
/// the combined steps to the full values. `None` when not even one step is
/// certain, in which case the caller takes a full division step.
fn lehmer_step(larger: &[u64], smaller: &[u64]) -> Option<(Vec<u64>, Vec<u64>)> {
    let shift = magnitude::bit_length(larger) - 63;
    let mut x = magnitude::to_u128(&magnitude::shift_right(larger, shift)).unwrap_or(0) as i128;
    let mut y = magnitude::to_u128(&magnitude::shift_right(smaller, shift)).unwrap_or(0) as i128;
    // The matrix [[a, b], [c, d]] maps (larger, smaller) to the current pair.
    let mut a: i128 = 1;
    let mut b: i128 = 0;
    let mut c: i128 = 0;
    let mut d: i128 = 1;
    loop {
        if y + c <= 0 || y + d <= 0 || x + a < 0 || x + b < 0 {
            break;
        }
        let quotient = (x + a) / (y + c);
        if quotient != (x + b) / (y + d) {
            break;
        }
        let next_c = a - quotient * c;
        a = c;
        c = next_c;
        let next_d = b - quotient * d;
        b = d;
        d = next_d;
        let next_y = x - quotient * y;
        x = y;
        y = next_y;
    }
    if b == 0 {
        return None;
    }
    let larger_value =
        Integer::from_sign_magnitude(false, magnitude::copy_range(larger, 0, larger.len()));
    let smaller_value =
        Integer::from_sign_magnitude(false, magnitude::copy_range(smaller, 0, smaller.len()));
    let first = combine(&larger_value, a, &smaller_value, b);
    let second = combine(&larger_value, c, &smaller_value, d);
    // The matrix is unimodular, so the gcd is unchanged; Knuth's test makes
    // both results the true (non-negative) Euclid remainders.
    let first = first.magnitude();
    let second = second.magnitude();
    if magnitude::is_less(magnitude::compare(&first, &second)) {
        Some((second, first))
    } else {
        Some((first, second))
    }
}

/// `left * left_factor + right * right_factor`.
fn combine(left: &Integer, left_factor: i128, right: &Integer, right_factor: i128) -> Integer {
    let left_part = multiply_small_factor(left, left_factor);
    let right_part = multiply_small_factor(right, right_factor);
    left_part.add(&right_part)
}

/// Linear in the size of `value`, so it needs no cancellation checks.
fn multiply_small_factor(value: &Integer, factor: i128) -> Integer {
    let product = value.multiply_checked(&Integer::from_i128(factor), None);
    match product {
        Ok(product) => product,
        // Without a run there is nothing to interrupt.
        Err(_) => Integer::ZERO,
    }
}

/// Binary (Stein's) gcd on double-width values.
fn binary_gcd(left: u128, right: u128) -> u128 {
    if left == 0 {
        return right;
    }
    if right == 0 {
        return left;
    }
    let common_twos = trailing_zero_bits(left | right);
    let mut odd = left >> trailing_zero_bits(left);
    let mut other = right;
    loop {
        other >>= trailing_zero_bits(other);
        if odd > other {
            let difference = odd - other;
            odd = other;
            other = difference;
        } else {
            other -= odd;
        }
        if other == 0 {
            return odd << common_twos;
        }
    }
}

fn trailing_zero_bits(value: u128) -> u32 {
    let low = value as u64;
    if low != 0 {
        magnitude::trailing_zero_bits(low)
    } else {
        64 + magnitude::trailing_zero_bits((value >> 64) as u64)
    }
}
