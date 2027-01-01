//! Polynomials in one variable over the field of the coordinates before it:
//! reduction, leading coefficients, greatest common divisors, and Sturm
//! sequences. A polynomial stands for its value at those coordinates.

use super::{Coordinate, Point};
use crate::counted;
use crate::limits::{Stop, Work};
use crate::polynomial::{self, Polynomial};

impl Point {
    /// A positive multiple (at the point) of `p` in which the algebraic
    /// coordinates before `variable` occur below the degree of their defining
    /// polynomials. `variable` itself and later ones stay as they are.
    pub(crate) fn reduce_below(
        &mut self,
        p: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Polynomial, Stop> {
        let mut result = self.put_rationals_below(p, variable, work)?;
        for index in (0..variable).rev() {
            let Some(defining) = self.defining(index).cloned() else {
                continue;
            };
            if polynomial::degree_in(&result, index) >= polynomial::degree_in(&defining, index) {
                result = self.positive_remainder(&result, &defining, index, work)?;
            }
        }
        Ok(result)
    }

    fn put_rationals_below(
        &self,
        p: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Polynomial, Stop> {
        let mut result = p.clone();
        for (index, coordinate) in self.coordinates[..variable].iter().enumerate() {
            if let Coordinate::Rational(value) = coordinate {
                result = polynomial::substitute_rational(&result, index, value, work)?;
            }
        }
        Ok(result)
    }

    /// The remainder of a positive multiple of `p` by `divisor` in `variable`.
    /// The leading coefficient of `divisor` is nonzero at the point.
    fn positive_remainder(
        &mut self,
        p: &Polynomial,
        divisor: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Polynomial, Stop> {
        work.reduction()?;
        let run = work.run();
        let (high, low) = (
            polynomial::degree_in(p, variable),
            polynomial::degree_in(divisor, variable),
        );
        if high < low {
            return Ok(p.clone());
        }
        // lc^(high - low + 1) * p = q * divisor + remainder.
        let remainder = counted::pseudo_remainder(p, divisor, variable, work)?;
        if remainder.is_zero() || (high - low + 1) % 2 == 0 {
            return Ok(polynomial::primitive(&remainder, run)?);
        }
        let leading = polynomial::leading_in(divisor, variable)?;
        let remainder = if self.sign_of_nonzero(&leading, work)? < 0 {
            remainder.negate()
        } else {
            remainder
        };
        Ok(polynomial::primitive(&remainder, run)?)
    }

    /// A positive multiple of `p`, in `variable` over the coordinates before
    /// it, whose leading coefficient is nonzero there (or zero itself).
    pub(crate) fn normalize(
        &mut self,
        p: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Polynomial, Stop> {
        let run = work.run();
        let mut result = self.reduce_below(p, variable, work)?;
        loop {
            if result.is_zero() {
                return Ok(result);
            }
            let leading = polynomial::leading_in(&result, variable)?;
            if self.sign_of(&leading, work)? != 0 {
                break;
            }
            result = polynomial::without_leading(&result, variable)?;
        }
        // Divide out what all coefficients share; it is nonzero at the point
        // because the leading coefficient is.
        let (divided, content) = counted::split_content(&result, variable, work)?;
        if polynomial::constant_value(&content).is_none() {
            result = if self.sign_of_nonzero(&content, work)? < 0 {
                divided.negate()
            } else {
                divided
            };
        }
        Ok(polynomial::primitive(&result, run)?)
    }

    /// The greatest common divisor at the point, up to a nonzero factor, with
    /// a leading coefficient that is nonzero there.
    pub(crate) fn common_divisor(
        &mut self,
        left: &Polynomial,
        right: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Polynomial, Stop> {
        let mut left = self.normalize(left, variable, work)?;
        let mut right = self.normalize(right, variable, work)?;
        if polynomial::degree_in(&left, variable) < polynomial::degree_in(&right, variable) {
            std::mem::swap(&mut left, &mut right);
        }
        while !right.is_zero() {
            if polynomial::degree_in(&right, variable) == 0 {
                return Ok(polynomial::one(self.variable_count));
            }
            work.reduction()?;
            let remainder = counted::pseudo_remainder(&left, &right, variable, work)?;
            left = right;
            right = self.normalize(&remainder, variable, work)?;
        }
        Ok(left)
    }

    /// The normalized polynomial without repeated roots at the point.
    pub(crate) fn square_free(
        &mut self,
        p: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Polynomial, Stop> {
        let p = self.normalize(p, variable, work)?;
        if polynomial::degree_in(&p, variable) <= 1 {
            return Ok(p);
        }
        let derivative = p.derivative(variable, work.run())?;
        let common = self.common_divisor(&p, &derivative, variable, work)?;
        if polynomial::degree_in(&common, variable) == 0 {
            return Ok(p);
        }
        work.reduction()?;
        // The remainder vanishes at the point, and the multiplier doesn't.
        let quotient = counted::pseudo_quotient(&p, &common, variable, work)?;
        self.normalize(&quotient, variable, work)
    }

    /// The Sturm sequence of a square-free polynomial, each member up to a
    /// positive factor at the point.
    pub(crate) fn sturm_sequence(
        &mut self,
        p: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Vec<Polynomial>, Stop> {
        let derivative = p.derivative(variable, work.run())?;
        let mut sequence = vec![p.clone(), self.normalize(&derivative, variable, work)?];
        loop {
            let last = sequence[sequence.len() - 1].clone();
            if last.is_zero() {
                sequence.pop();
                return Ok(sequence);
            }
            if polynomial::degree_in(&last, variable) == 0 {
                return Ok(sequence);
            }
            let before = sequence[sequence.len() - 2].clone();
            let remainder = self.positive_remainder(&before, &last, variable, work)?;
            let next = self.normalize(&remainder.negate(), variable, work)?;
            sequence.push(next);
        }
    }
}
