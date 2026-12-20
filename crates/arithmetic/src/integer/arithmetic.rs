//! Ring operations and floor division.

use std::cmp::Ordering;

use verin_execution::{Interrupt, Run};

use super::{Integer, Representation};
use crate::ArithmeticError;
use crate::magnitude;

impl Integer {
    pub fn add(&self, other: &Integer) -> Integer {
        if let (Representation::Small(left), Representation::Small(right)) =
            (&self.representation, &other.representation)
        {
            return Integer::from_i128(*left as i128 + *right as i128);
        }
        add_signed(
            self.is_negative(),
            self.words(&mut [0]),
            other.is_negative(),
            other.words(&mut [0]),
        )
    }

    pub fn subtract(&self, other: &Integer) -> Integer {
        if let (Representation::Small(left), Representation::Small(right)) =
            (&self.representation, &other.representation)
        {
            return Integer::from_i128(*left as i128 - *right as i128);
        }
        // `-other` is negative exactly when `other` is positive.
        let other_negative = other.signum() > 0;
        add_signed(
            self.is_negative(),
            self.words(&mut [0]),
            other_negative,
            other.words(&mut [0]),
        )
    }

    /// Cancellable: large products check `run` between limb rows.
    pub fn multiply(&self, other: &Integer, run: &Run) -> Result<Integer, Interrupt> {
        self.multiply_checked(other, Some(run))
    }

    /// Multiply by `other`, reusing an owned magnitude for a one-limb factor.
    pub fn multiply_assign(&mut self, other: &Integer, run: &Run) -> Result<(), Interrupt> {
        let mut word = [0];
        if let &[factor] = other.words(&mut word)
            && let Representation::Big { negative, limbs } = &mut self.representation
        {
            let sign = *negative != other.is_negative();
            if factor != 1 {
                magnitude::multiply_add_limb(limbs, factor, 0);
            }
            self.representation =
                Integer::from_sign_magnitude(sign, std::mem::take(limbs)).representation;
        } else {
            *self = self.multiply(other, run)?;
        }
        Ok(())
    }

    /// Quotient rounded toward negative infinity and the matching remainder,
    /// which is zero or has the sign of the divisor, so
    /// `quotient * divisor + remainder == self` and `|remainder| < |divisor|`.
    pub fn divide_floor(
        &self,
        divisor: &Integer,
        run: &Run,
    ) -> Result<(Integer, Integer), ArithmeticError> {
        if divisor.is_zero() {
            return Err(ArithmeticError::DivisionByZero);
        }
        if let (Representation::Small(dividend), Representation::Small(divisor)) =
            (&self.representation, &divisor.representation)
        {
            // In i128 neither `i64::MIN / -1` nor the adjustment overflows.
            let dividend = *dividend as i128;
            let divisor = *divisor as i128;
            let mut quotient = dividend / divisor;
            let mut remainder = dividend % divisor;
            if remainder != 0 && (remainder < 0) != (divisor < 0) {
                quotient -= 1;
                remainder += divisor;
            }
            return Ok((Integer::from_i128(quotient), Integer::from_i128(remainder)));
        }
        let dividend_negative = self.is_negative();
        let divisor_negative = divisor.is_negative();
        let mut word = [0];
        let divisor_magnitude = divisor.words(&mut word);
        let (quotient_magnitude, remainder_magnitude) =
            magnitude::divide(self.words(&mut [0]), divisor_magnitude, Some(run))?;
        if dividend_negative == divisor_negative {
            return Ok((
                Integer::from_sign_magnitude(false, quotient_magnitude),
                Integer::from_sign_magnitude(divisor_negative, remainder_magnitude),
            ));
        }
        // Signs differ: the truncated quotient is negative, so floor moves it
        // down by one when there is a remainder.
        if remainder_magnitude.is_empty() {
            return Ok((
                Integer::from_sign_magnitude(true, quotient_magnitude),
                Integer::ZERO,
            ));
        }
        let quotient = magnitude::add_limb(&quotient_magnitude, 1);
        let remainder = magnitude::subtract(divisor_magnitude, &remainder_magnitude);
        Ok((
            Integer::from_sign_magnitude(true, quotient),
            Integer::from_sign_magnitude(divisor_negative, remainder),
        ))
    }

    /// The product, checking `run` when there is one.
    pub(crate) fn multiply_checked(
        &self,
        other: &Integer,
        run: Option<&Run>,
    ) -> Result<Integer, Interrupt> {
        if let (Representation::Small(left), Representation::Small(right)) =
            (&self.representation, &other.representation)
        {
            return Ok(Integer::from_i128(*left as i128 * *right as i128));
        }
        let product = magnitude::multiply(self.words(&mut [0]), other.words(&mut [0]), run)?;
        let negative = self.is_negative() != other.is_negative();
        Ok(Integer::from_sign_magnitude(negative, product))
    }

    /// `self / divisor` for a nonzero divisor that divides `self` exactly.
    pub(crate) fn divide_exact(&self, divisor: &Integer, run: &Run) -> Result<Integer, Interrupt> {
        if let (Representation::Small(dividend), Representation::Small(divisor)) =
            (&self.representation, &divisor.representation)
        {
            return Ok(Integer::from_i128(*dividend as i128 / *divisor as i128));
        }
        let (quotient, _) =
            magnitude::divide(self.words(&mut [0]), divisor.words(&mut [0]), Some(run))?;
        let negative = self.is_negative() != divisor.is_negative();
        Ok(Integer::from_sign_magnitude(negative, quotient))
    }
}

/// `(±left) + (±right)` from signs and magnitudes.
pub(super) fn add_signed(
    left_negative: bool,
    left: &[u64],
    right_negative: bool,
    right: &[u64],
) -> Integer {
    if left_negative == right_negative {
        return Integer::from_sign_magnitude(left_negative, magnitude::add(left, right));
    }
    match magnitude::compare(left, right) {
        Ordering::Equal => Integer::ZERO,
        Ordering::Greater => {
            Integer::from_sign_magnitude(left_negative, magnitude::subtract(left, right))
        }
        Ordering::Less => {
            Integer::from_sign_magnitude(right_negative, magnitude::subtract(right, left))
        }
    }
}
