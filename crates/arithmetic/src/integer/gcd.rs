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
            // At most 2^63, including gcd(i64::MIN, 0).
            return Ok(Integer::from_i128(value as i128));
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
    let first = combine(larger, a, smaller, b);
    let second = combine(larger, c, smaller, d);
    // The matrix is unimodular, so the gcd is unchanged; Knuth's test makes
    // both results the true (non-negative) Euclid remainders.
    let first = first.into_magnitude();
    let second = second.into_magnitude();
    if magnitude::is_less(magnitude::compare(&first, &second)) {
        Some((second, first))
    } else {
        Some((first, second))
    }
}

/// `left * left_factor + right * right_factor`.
fn combine(left: &[u64], left_factor: i128, right: &[u64], right_factor: i128) -> Integer {
    // The prefix test bounds each matrix entry in magnitude by 2^63.
    // Multiply directly from the two input slices instead of packing them
    // as temporary Integers for both rows of the matrix.
    let left_part =
        magnitude::multiply_limb(left, magnitude::magnitude_of_i128(left_factor) as u64);
    let right_part =
        magnitude::multiply_limb(right, magnitude::magnitude_of_i128(right_factor) as u64);
    super::arithmetic::add_signed(left_factor < 0, &left_part, right_factor < 0, &right_part)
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
