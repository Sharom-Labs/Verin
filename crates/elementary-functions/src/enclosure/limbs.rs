//! Unsigned fixed-length magnitudes for the inner loops of the series, so
//! that a term costs no allocation: every value is a nonnegative integer of
//! `length` little-endian 64-bit limbs, updated in place.
//!
//! The series keep signs out of these loops (each term's sign follows from
//! its index and the argument's sign, so positive and negative terms go to
//! separate sums). Every operation is exact or truncates once (toward zero,
//! within one unit, like [`super::fixed`]); a result that would not fit is
//! refused with `NotDetermined` instead of losing its high bits, so a wrong
//! size can cost precision but never soundness.

use cedar_arithmetic::{ArithmeticError, Integer};

use super::fixed::Result;

/// Limbs for magnitudes below `2^(scale + 4)`: room for values below 16 at
/// `scale` (every series value here is below 4).
pub(crate) fn length_for(scale: u64) -> usize {
    (scale as usize + 4) / 64 + 1
}

#[derive(Clone, Debug)]
pub(crate) struct Magnitude {
    limbs: Vec<u64>,
}

fn overflow() -> ArithmeticError {
    ArithmeticError::NotDetermined
}

impl Magnitude {
    pub(crate) fn zero(length: usize) -> Magnitude {
        Magnitude {
            limbs: vec![0; length],
        }
    }

    /// `|value|`, refused if it needs more than `length` limbs.
    pub(crate) fn of(value: &Integer, length: usize) -> Result<Magnitude> {
        let source = value.magnitude_limbs();
        if source.len() > length {
            return Err(overflow());
        }
        let mut limbs = vec![0; length];
        limbs[..source.len()].copy_from_slice(&source);
        Ok(Magnitude { limbs })
    }

    /// The value with this sign.
    pub(crate) fn to_integer(&self, negative: bool) -> Integer {
        Integer::from_sign_and_limbs(negative, self.limbs.clone())
    }

    /// `self ← self + other` (exact).
    pub(crate) fn add(&mut self, other: &Magnitude) -> Result<()> {
        let mut carry = 0u64;
        let mut index = 0;
        while index < self.limbs.len() {
            let (sum, first) = self.limbs[index].overflowing_add(other.limbs[index]);
            let (sum, second) = sum.overflowing_add(carry);
            self.limbs[index] = sum;
            carry = u64::from(first) + u64::from(second);
            index += 1;
        }
        if carry != 0 {
            return Err(overflow());
        }
        Ok(())
    }

    /// `self ← ⌊self / divisor⌋` for `divisor > 0` (within one unit).
    pub(crate) fn divide(&mut self, divisor: u64) {
        let divisor = u128::from(divisor);
        let mut remainder = 0u128;
        let mut index = self.limbs.len();
        while index > 0 {
            index -= 1;
            let current = (remainder << 64) | u128::from(self.limbs[index]);
            self.limbs[index] = (current / divisor) as u64;
            remainder = current % divisor;
        }
    }

    /// `self ← ⌊other / divisor⌋` for `divisor > 0` (within one unit).
    pub(crate) fn divide_from(&mut self, other: &Magnitude, divisor: u64) {
        self.limbs.copy_from_slice(&other.limbs);
        self.divide(divisor);
    }

    /// `self ← ⌊self · other / 2^shift⌋` (within one unit), using `product`
    /// as scratch space.
    pub(crate) fn multiply_shift(
        &mut self,
        other: &Magnitude,
        shift: u64,
        product: &mut Vec<u64>,
    ) -> Result<()> {
        let length = self.limbs.len();
        product.clear();
        product.resize(2 * length, 0);
        let mut i = 0;
        while i < length {
            let left = u128::from(self.limbs[i]);
            if left != 0 {
                let mut carry = 0u128;
                let mut j = 0;
                while j < length {
                    let current =
                        left * u128::from(other.limbs[j]) + u128::from(product[i + j]) + carry;
                    product[i + j] = current as u64;
                    carry = current >> 64;
                    j += 1;
                }
                product[i + length] = carry as u64;
            }
            i += 1;
        }
        // Shift right by `shift` bits into self; anything left above the
        // top limb would be lost, so it is refused.
        let whole = (shift / 64) as usize;
        let part = (shift % 64) as u32;
        let mut index = 0;
        while index < length {
            let source = index + whole;
            let low = if source < product.len() {
                product[source]
            } else {
                0
            };
            let high = if source + 1 < product.len() {
                product[source + 1]
            } else {
                0
            };
            self.limbs[index] = if part == 0 {
                low
            } else {
                (low >> part) | (high << (64 - part))
            };
            index += 1;
        }
        let mut above = length + whole;
        if part != 0 && above < product.len() && product[above] >> part != 0 {
            return Err(overflow());
        }
        if part != 0 {
            above += 1;
        }
        while above < product.len() {
            if product[above] != 0 {
                return Err(overflow());
            }
            above += 1;
        }
        Ok(())
    }
}

impl Magnitude {
    /// `self ← self · factor` (exact).
    pub(crate) fn multiply_small(&mut self, factor: u64) -> Result<()> {
        let factor = u128::from(factor);
        let mut carry = 0u128;
        let mut index = 0;
        while index < self.limbs.len() {
            let current = u128::from(self.limbs[index]) * factor + carry;
            self.limbs[index] = current as u64;
            carry = current >> 64;
            index += 1;
        }
        if carry != 0 {
            return Err(overflow());
        }
        Ok(())
    }

    /// `self ← other` (same length).
    pub(crate) fn assign(&mut self, other: &Magnitude) {
        self.limbs.copy_from_slice(&other.limbs);
    }
}

/// A sum of signed terms kept as two magnitudes (exact).
pub(crate) struct SignedSum {
    positive: Magnitude,
    negative: Magnitude,
}

impl SignedSum {
    pub(crate) fn new(length: usize) -> SignedSum {
        SignedSum {
            positive: Magnitude::zero(length),
            negative: Magnitude::zero(length),
        }
    }

    pub(crate) fn add(&mut self, term: &Magnitude, negative: bool) -> Result<()> {
        if negative {
            self.negative.add(term)
        } else {
            self.positive.add(term)
        }
    }

    pub(crate) fn to_integer(&self) -> Integer {
        self.positive
            .to_integer(false)
            .subtract(&self.negative.to_integer(false))
    }
}
