//! The sign of a polynomial at a point.

use verin_arithmetic::{Integer, Rational};

use super::{AlgebraicCoordinate, Coordinate, Interval, Point};
use crate::counted;
use crate::limits::{Limit, Stop, Work};
use crate::polynomial::{self, Polynomial};

/// Rounds of refinement before the exact test for zero.
const ROUNDS_BEFORE_EXACT_TEST: u32 = 3;

impl Point {
    /// A positive multiple of `p` with the rational coordinates put in.
    pub(crate) fn put_rationals(
        &self,
        p: &Polynomial,
        work: &Work<'_>,
    ) -> Result<Polynomial, Stop> {
        let mut result = p.clone();
        for (index, coordinate) in self.coordinates.iter().enumerate() {
            if let Coordinate::Rational(value) = coordinate {
                result = polynomial::substitute_rational(&result, index, value, work)?;
            }
        }
        Ok(result)
    }

    /// The sign (-1, 0, or 1) of `p`, whose variables all have coordinates.
    pub(crate) fn sign_of(&mut self, p: &Polynomial, work: &Work<'_>) -> Result<i32, Stop> {
        self.sign(p, false, work)
    }

    /// The sign of `p` when it is known not to be zero.
    pub(crate) fn sign_of_nonzero(&mut self, p: &Polynomial, work: &Work<'_>) -> Result<i32, Stop> {
        self.sign(p, true, work)
    }

    fn sign(&mut self, p: &Polynomial, nonzero: bool, work: &Work<'_>) -> Result<i32, Stop> {
        let mut p = self.put_rationals(p, work)?;
        let mut nonzero = nonzero;
        let mut round: u32 = 0;
        loop {
            work.run().check()?;
            if let Some(value) = polynomial::constant_value(&p) {
                return Ok(value.signum());
            }
            let used = polynomial::used_variables(&p);
            if used.iter().any(|&variable| variable >= self.len()) {
                // A caller's mistake; no sign is claimed.
                return Err(Stop::Limit(Limit::CertificateRejected));
            }
            if let Some(sign) = self.enclose(&p, work)?.sign() {
                return Ok(sign);
            }
            if round == ROUNDS_BEFORE_EXACT_TEST && !nonzero {
                if self.is_zero(&p, work)? {
                    return Ok(0);
                }
                nonzero = true;
            }
            round += 1;
            if nonzero {
                // Ends because the value isn't zero; counted all the same.
                work.reduction()?;
            }
            // The exact test may have found that a coordinate is rational.
            for variable in used {
                self.halve(variable, 1u32 << round.min(8), work)?;
            }
            p = self.put_rationals(&p, work)?;
        }
    }

    /// An interval that holds the value of `p`.
    pub(crate) fn enclose(&self, p: &Polynomial, work: &Work<'_>) -> Result<Interval, Stop> {
        let run = work.run();
        counted::count_enclosure(
            p,
            self.coordinates.iter().map(|c| {
                let (lower, _) = c.bounds();
                lower.numerator().bit_length() + lower.denominator().bit_length()
            }),
            work,
        )?;
        let mut sum = Interval::exact(Rational::ZERO);
        for (monomial, coefficient) in p.terms() {
            run.check()?;
            let mut term = Interval::exact(Rational::from_integer(coefficient.clone()));
            for (index, &exponent) in monomial.exponents().iter().enumerate() {
                if exponent == 0 {
                    continue;
                }
                let Some(coordinate) = self.coordinates.get(index) else {
                    return Err(Stop::Limit(Limit::CertificateRejected));
                };
                let (lower, upper) = coordinate.bounds();
                let range = Interval {
                    lower: lower.clone(),
                    upper: upper.clone(),
                };
                term = term.multiply(&range.power(exponent, run)?, run)?;
            }
            sum = sum.add(&term, run)?;
        }
        Ok(sum)
    }

    /// Whether `p(α) = 0`, by exact division. Rational coordinates are put in
    /// already.
    fn is_zero(&mut self, p: &Polynomial, work: &Work<'_>) -> Result<bool, Stop> {
        let Some(variable) = polynomial::main_variable(p) else {
            return Ok(p.is_zero());
        };
        let Some(defining) = self.defining(variable).cloned() else {
            let p = self.put_rationals(p, work)?;
            return self.is_zero(&p, work);
        };
        let p = self.reduce_below(p, variable, work)?;
        let common = self.common_divisor(&defining, &p, variable, work)?;
        self.has_root(&common, variable, work)
    }

    /// Whether a divisor (over the coordinates before `variable`) of the
    /// defining polynomial of `variable` vanishes at its coordinate: the one
    /// root in the interval is simple, so the divisor has it exactly when it
    /// changes sign there.
    fn has_root(
        &mut self,
        divisor: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<bool, Stop> {
        if polynomial::degree_in(divisor, variable) == 0 {
            return Ok(false);
        }
        let (lower, upper) = match &self.coordinates[variable] {
            Coordinate::Algebraic(found) => (found.lower.clone(), found.upper.clone()),
            Coordinate::Rational(value) => {
                let value = value.clone();
                return Ok(self.sign_over(divisor, variable, &value, work)? == 0);
            }
        };
        let low = self.sign_over(divisor, variable, &lower, work)?;
        let high = self.sign_over(divisor, variable, &upper, work)?;
        Ok(low != high)
    }

    /// The sign of `p(α_0, ..., α_(variable-1), value)`.
    pub(crate) fn sign_over(
        &mut self,
        p: &Polynomial,
        variable: usize,
        value: &Rational,
        work: &Work<'_>,
    ) -> Result<i32, Stop> {
        let p = polynomial::substitute_rational(p, variable, value, work)?;
        self.sign_of(&p, work)
    }

    /// Shrinks the interval of a coordinate by the factor `2^-bits` at least.
    /// The coordinate becomes rational when its root turns out to be.
    pub(crate) fn halve(
        &mut self,
        variable: usize,
        bits: u32,
        work: &Work<'_>,
    ) -> Result<(), Stop> {
        let Coordinate::Algebraic(found) = self.coordinates[variable].clone() else {
            return Ok(());
        };
        let refined = self.refine(found, variable, bits, work)?;
        self.coordinates[variable] = refined;
        Ok(())
    }

    /// The coordinate `found`, belonging to `variable` over the coordinates
    /// before it, in an interval narrower by `2^-bits` at least.
    pub(crate) fn refine(
        &mut self,
        found: AlgebraicCoordinate,
        variable: usize,
        bits: u32,
        work: &Work<'_>,
    ) -> Result<Coordinate, Stop> {
        let run = work.run();
        if let Some(dense) = polynomial::to_univariate(&found.polynomial, variable) {
            let width = found.upper.subtract(&found.lower, run)?;
            // The target 2^-target is at most width * 2^-bits.
            let inverse = width.reciprocal()?;
            let size = inverse
                .numerator()
                .bit_length()
                .saturating_sub(inverse.denominator().bit_length())
                .saturating_add(1);
            let target = size.saturating_add(u64::from(bits));
            let interval = verin_polynomials::RealInterval {
                lower: found.lower.clone(),
                upper: found.upper.clone(),
            };
            counted::count_evaluations(&dense, target, 8, work)?;
            let refined = dense.refine_real_root(&interval, target, run)?;
            if refined.is_exact() {
                return Ok(Coordinate::Rational(refined.lower));
            }
            return Ok(Coordinate::Algebraic(AlgebraicCoordinate {
                polynomial: found.polynomial,
                lower: refined.lower,
                upper: refined.upper,
            }));
        }
        let half = Rational::new(Integer::ONE, Integer::from_i64(2), run)?;
        let AlgebraicCoordinate {
            polynomial,
            mut lower,
            mut upper,
        } = found;
        let low = self.sign_over(&polynomial, variable, &lower, work)?;
        for _ in 0..bits {
            let middle = lower.add(&upper, run)?.multiply(&half, run)?;
            let sign = self.sign_over(&polynomial, variable, &middle, work)?;
            if sign == 0 {
                return Ok(Coordinate::Rational(middle));
            }
            if sign == low {
                lower = middle;
            } else {
                upper = middle;
            }
        }
        Ok(Coordinate::Algebraic(AlgebraicCoordinate {
            polynomial,
            lower,
            upper,
        }))
    }
}
