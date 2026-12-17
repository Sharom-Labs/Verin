//! Arithmetic modulo a machine-word modulus.

mod montgomery;

pub(crate) use montgomery::Montgomery;

use crate::extended_gcd::extended_gcd_u64;

/// A modulus `m ≥ 1` for arithmetic on residues `0..m`.
///
/// Residues are plain `u64` values in `0..m`; every method expects reduced
/// inputs (use [`Modulus::reduce`]) and returns reduced results. Products go
/// through a 128-bit remainder; powers of odd moduli use Montgomery
/// multiplication.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Modulus {
    value: u64,
}

impl Modulus {
    /// `None` for zero, which is not a modulus.
    pub fn new(value: u64) -> Option<Modulus> {
        if value == 0 {
            None
        } else {
            Some(Modulus { value })
        }
    }

    pub fn value(&self) -> u64 {
        self.value
    }

    pub fn reduce(&self, value: u64) -> u64 {
        value % self.value
    }

    /// The residue of a signed value.
    pub fn reduce_signed(&self, value: i64) -> u64 {
        let reduced = (value as i128).rem_euclid(self.value as i128);
        reduced as u64
    }

    pub fn add(&self, left: u64, right: u64) -> u64 {
        // In u128 the sum cannot overflow.
        let sum = left as u128 + right as u128;
        if sum >= self.value as u128 {
            (sum - self.value as u128) as u64
        } else {
            sum as u64
        }
    }

    pub fn subtract(&self, left: u64, right: u64) -> u64 {
        if left >= right {
            left - right
        } else {
            // right ≤ m - 1, so m - right + left < m.
            self.value - right + left
        }
    }

    pub fn negate(&self, value: u64) -> u64 {
        if value == 0 { 0 } else { self.value - value }
    }

    pub fn multiply(&self, left: u64, right: u64) -> u64 {
        ((left as u128 * right as u128) % self.value as u128) as u64
    }

    /// `base^exponent`; `0^0` is 1 (reduced, so 0 when the modulus is 1).
    pub fn power(&self, base: u64, exponent: u64) -> u64 {
        if self.value == 1 {
            return 0;
        }
        if self.value % 2 == 1 {
            let montgomery = Montgomery::new(self.value);
            return montgomery.power(base, exponent);
        }
        let mut result = 1;
        let mut square = base;
        let mut remaining = exponent;
        while remaining > 0 {
            if remaining % 2 == 1 {
                result = self.multiply(result, square);
            }
            square = self.multiply(square, square);
            remaining /= 2;
        }
        result
    }

    /// The inverse of `value`, or `None` when `value` and the modulus share
    /// a factor (then no inverse exists).
    pub fn inverse(&self, value: u64) -> Option<u64> {
        let (gcd, coefficient, _) = extended_gcd_u64(value, self.value);
        if gcd != 1 {
            return None;
        }
        let reduced = coefficient.rem_euclid(self.value as i128);
        Some(reduced as u64)
    }

    /// `left / right`, or `None` when `right` has no inverse.
    pub fn divide(&self, left: u64, right: u64) -> Option<u64> {
        let inverse = self.inverse(right)?;
        Some(self.multiply(left, inverse))
    }
}
