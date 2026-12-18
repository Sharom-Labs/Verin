//! A deliberately plain reference polynomial over the Gaussian rationals
//! (`I` is a coefficient, not an atom): dense exponent vectors in a
//! `BTreeMap` (derived order: lexicographic, first atom most significant),
//! schoolbook products, and one-divisor division. Independent of
//! `verin-polynomials` and of `verin-algebra`'s conversion, so a bug has
//! to exist in both to slip through.

use std::collections::BTreeMap;

use verin_arithmetic::ArithmeticError;
use verin_execution::Run;
use verin_kernel::Error;

use crate::core::{radical::RadicalAlgebra, reading::ReadingAlgebra};

use super::super::gaussian::Gaussian;

/// Readings larger than this are left to sampling.
pub(crate) const MAXIMUM_TERMS: usize = 20_000;
/// The largest exponent of an atom in a reading. Far below `u32::MAX`, so
/// that the few small shifts and sums made after reading (`shift`, the
/// Gröbner term products) cannot wrap in release builds, where overflow is
/// unchecked (B12 in docs/design/checker-extraction.md).
pub(crate) const MAXIMUM_DEGREE: u32 = 1 << 24;

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Polynomial {
    width: usize,
    terms: BTreeMap<Vec<u32>, Gaussian>,
}

impl Polynomial {
    pub(crate) fn constant(width: usize, value: Gaussian) -> Polynomial {
        let mut terms = BTreeMap::new();
        if !value.is_zero() {
            terms.insert(vec![0; width], value);
        }
        Polynomial { width, terms }
    }

    pub(super) fn monomial(exponents: Vec<u32>) -> Polynomial {
        Polynomial {
            width: exponents.len(),
            terms: BTreeMap::from([(exponents, Gaussian::ONE)]),
        }
    }

    pub(crate) fn atom(width: usize, index: usize) -> Polynomial {
        let mut exponents = vec![0; width];
        exponents[index] = 1;
        let mut terms = BTreeMap::new();
        terms.insert(exponents, Gaussian::ONE);
        Polynomial { width, terms }
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The terms: exponents by atom, and nonzero coefficients.
    pub(crate) fn terms(&self) -> impl Iterator<Item = (&Vec<u32>, &Gaussian)> {
        self.terms.iter()
    }

    /// Reconstitute the reference polynomial from its two sparse coordinates.
    pub(super) fn from_pair(
        width: usize,
        pair: crate::core::identity::GaussianPolynomial,
    ) -> Option<Self> {
        if pair.real.terms().len() + pair.imaginary.terms().len() > 2 * MAXIMUM_TERMS {
            return None;
        }
        let mut terms = BTreeMap::new();
        for (m, real) in pair.real.terms() {
            terms.insert(
                m.exponents().to_vec(),
                Gaussian {
                    real: real.clone(),
                    imaginary: verin_arithmetic::Rational::ZERO,
                },
            );
        }
        for (m, imaginary) in pair.imaginary.terms() {
            terms
                .entry(m.exponents().to_vec())
                .or_insert(Gaussian::ZERO)
                .imaginary = imaginary.clone();
        }
        Some(Self { width, terms })
    }

    pub(crate) fn is_one(&self) -> bool {
        self.terms.len() == 1
            && self.terms.iter().all(|(exponents, value)| {
                *value == Gaussian::ONE && exponents.iter().all(|&e| e == 0)
            })
    }

    pub(crate) fn is_constant(&self) -> bool {
        self.terms
            .keys()
            .all(|exponents| exponents.iter().all(|&e| e == 0))
    }

    pub(crate) fn total_degree(&self) -> u64 {
        self.terms
            .keys()
            .map(|exponents| exponents.iter().map(|&e| u64::from(e)).sum())
            .max()
            .unwrap_or(0)
    }

    fn add_term(
        &mut self,
        exponents: Vec<u32>,
        value: Gaussian,
        run: &Run,
    ) -> Result<(), ArithmeticError> {
        let sum = match self.terms.get(&exponents) {
            Some(old) => old.add(&value, run)?,
            None => value,
        };
        if sum.is_zero() {
            self.terms.remove(&exponents);
        } else {
            self.terms.insert(exponents, sum);
        }
        Ok(())
    }

    pub(crate) fn add(
        &self,
        other: &Polynomial,
        ctx: &verin_kernel::Ctx<'_>,
    ) -> Result<Polynomial, Error> {
        Ok(self.add_in(other, ctx.run())?)
    }

    fn add_in(&self, other: &Polynomial, run: &Run) -> Result<Polynomial, ArithmeticError> {
        let mut result = self.clone();
        for (exponents, value) in &other.terms {
            result.add_term(exponents.clone(), value.clone(), run)?;
        }
        Ok(result)
    }

    pub(crate) fn negate(&self) -> Polynomial {
        Polynomial {
            width: self.width,
            terms: self
                .terms
                .iter()
                .map(|(exponents, value)| (exponents.clone(), value.negate()))
                .collect(),
        }
    }

    /// The product, or `None` past [`MAXIMUM_TERMS`].
    pub(crate) fn multiply(
        &self,
        other: &Polynomial,
        ctx: &verin_kernel::Ctx<'_>,
    ) -> Result<Option<Polynomial>, Error> {
        Ok(self.multiply_in(other, ctx.run())?)
    }

    fn multiply_in(
        &self,
        other: &Polynomial,
        run: &Run,
    ) -> Result<Option<Polynomial>, ArithmeticError> {
        if self.terms.len().saturating_mul(other.terms.len()) > MAXIMUM_TERMS * 8 {
            return Ok(None);
        }
        let mut result = Polynomial::constant(self.width, Gaussian::ZERO);
        for (left, a) in &self.terms {
            run.check()?;
            for (right, b) in &other.terms {
                let Some(exponents) = left
                    .iter()
                    .zip(right)
                    .map(|(x, y)| x.checked_add(*y).filter(|&n| n <= MAXIMUM_DEGREE))
                    .collect::<Option<Vec<_>>>()
                else {
                    return Ok(None);
                };
                result.add_term(exponents, a.multiply(b, run)?, run)?;
            }
        }
        Ok((result.terms.len() <= MAXIMUM_TERMS).then_some(result))
    }

    fn power_in(&self, exponent: u64, run: &Run) -> Result<Option<Polynomial>, ArithmeticError> {
        if exponent == 0 || self.is_one() {
            return Ok(Some(Polynomial::constant(self.width, Gaussian::ONE)));
        }
        if let Some((exponents, value)) = self.terms.iter().next()
            && self.terms.len() == 1
        {
            // A monomial: no products of sums.
            let mut power = Gaussian::ONE;
            for _ in 0..exponent {
                power = power.multiply(value, run)?;
            }
            let raised = exponents
                .iter()
                .map(|&e| {
                    u64::from(e)
                        .checked_mul(exponent)
                        .and_then(|n| u32::try_from(n).ok())
                        .filter(|&n| n <= MAXIMUM_DEGREE)
                })
                .collect::<Option<Vec<u32>>>();
            let Some(raised) = raised else {
                return Ok(None);
            };
            let mut terms = BTreeMap::new();
            terms.insert(raised, power);
            return Ok(Some(Polynomial {
                width: self.width,
                terms,
            }));
        }
        let mut result = self.clone();
        for _ in 1..exponent {
            match result.multiply_in(self, run)? {
                Some(product) => result = product,
                None => return Ok(None),
            }
        }
        Ok(Some(result))
    }

    /// `(quotient, remainder)` of `dividend` by `self`, stopping at the
    /// first leading term `self`'s leading term does not divide (for one
    /// variable, ordinary division with remainder). `None` past the size
    /// limit.
    pub(crate) fn divide(
        &self,
        dividend: &Polynomial,
        ctx: &verin_kernel::Ctx<'_>,
    ) -> Result<Option<(Polynomial, Polynomial)>, Error> {
        let Some((lead, lead_value)) = self.terms.last_key_value() else {
            return Ok(None);
        };
        let mut quotient = Polynomial::constant(self.width, Gaussian::ZERO);
        let mut remainder = dividend.clone();
        let mut steps = 0usize;
        while let Some((top, top_value)) = remainder.terms.last_key_value() {
            ctx.check()?;
            steps += 1;
            if steps > MAXIMUM_TERMS {
                return Ok(None);
            }
            if !top.iter().zip(lead).all(|(t, l)| t >= l) {
                break;
            }
            let shift: Vec<u32> = top.iter().zip(lead).map(|(t, l)| t - l).collect();
            let factor = top_value.divide(lead_value, ctx.run())?.negate();
            for (exponents, value) in &self.terms {
                let Some(shifted) = exponents
                    .iter()
                    .zip(&shift)
                    .map(|(x, y)| x.checked_add(*y))
                    .collect::<Option<Vec<_>>>()
                else {
                    return Ok(None);
                };
                remainder.add_term(shifted, value.multiply(&factor, ctx.run())?, ctx.run())?;
            }
            quotient.terms.insert(shift, factor.negate());
        }
        Ok(Some((quotient, remainder)))
    }

    /// The atoms the polynomial actually uses.
    pub(crate) fn used_atoms(&self) -> Vec<usize> {
        (0..self.width)
            .filter(|&index| self.terms.keys().any(|exponents| exponents[index] > 0))
            .collect()
    }

    pub(crate) fn scale(
        &self,
        factor: &Gaussian,
        ctx: &verin_kernel::Ctx<'_>,
    ) -> Result<Polynomial, Error> {
        let mut terms = BTreeMap::new();
        if !factor.is_zero() {
            for (exponents, value) in &self.terms {
                terms.insert(exponents.clone(), value.multiply(factor, ctx.run())?);
            }
        }
        Ok(Polynomial {
            width: self.width,
            terms,
        })
    }

    /// The constant value, for a constant polynomial.
    pub(crate) fn constant_value(&self) -> Option<Gaussian> {
        if !self.is_constant() {
            return None;
        }
        Some(
            self.terms
                .values()
                .next()
                .cloned()
                .unwrap_or(Gaussian::ZERO),
        )
    }

    /// The degree in atom `index`; `None` for zero.
    pub(crate) fn degree_in(&self, index: usize) -> Option<usize> {
        self.terms
            .keys()
            .map(|exponents| exponents[index] as usize)
            .max()
    }

    pub(super) fn leading_in(&self, axis: usize, degree: usize) -> Self {
        let terms = self
            .terms
            .iter()
            .filter(|(m, _)| m[axis] as usize == degree)
            .map(|(m, c)| {
                let mut m = m.clone();
                m[axis] = 0;
                (m, c.clone())
            })
            .collect();
        Self {
            width: self.width,
            terms,
        }
    }

    pub(super) fn derivative_in(
        &self,
        axis: usize,
        ctx: &verin_kernel::Ctx<'_>,
    ) -> Result<Self, Error> {
        let mut terms = BTreeMap::new();
        for (m, c) in &self.terms {
            if m[axis] != 0 {
                let mut power = m.clone();
                power[axis] -= 1;
                terms.insert(
                    power,
                    c.multiply(&Gaussian::from_i64(i64::from(m[axis])), ctx.run())?,
                );
            }
        }
        Ok(Self {
            width: self.width,
            terms,
        })
    }

    /// The coefficients in atom `index`, lowest first (polynomials in the
    /// other atoms); empty for zero.
    pub(crate) fn coefficients_in(&self, index: usize) -> Vec<Polynomial> {
        let length = self.degree_in(index).map_or(0, |degree| degree + 1);
        let mut coefficients = vec![Polynomial::constant(self.width, Gaussian::ZERO); length];
        for (exponents, value) in &self.terms {
            let mut rest = exponents.clone();
            rest[index] = 0;
            coefficients[exponents[index] as usize]
                .terms
                .insert(rest, value.clone());
        }
        coefficients
    }

    /// `self` times atom `index` to the power `exponent`.
    pub(crate) fn shift(&self, index: usize, exponent: u32) -> Polynomial {
        Polynomial {
            width: self.width,
            terms: self
                .terms
                .iter()
                .map(|(exponents, value)| {
                    let mut shifted = exponents.clone();
                    shifted[index] = shifted[index]
                        .checked_add(exponent)
                        .expect("reading degrees are at most MAXIMUM_DEGREE");
                    (shifted, value.clone())
                })
                .collect(),
        }
    }

    /// The value with each atom `k` set to `values[k]`.
    pub(crate) fn evaluate(
        &self,
        values: &[Gaussian],
        ctx: &verin_kernel::Ctx<'_>,
    ) -> Result<Gaussian, Error> {
        let run = ctx.run();
        let mut total = Gaussian::ZERO;
        for (exponents, value) in &self.terms {
            let mut term = value.clone();
            for (atom, &exponent) in values.iter().zip(exponents) {
                for _ in 0..exponent {
                    term = term.multiply(atom, run)?;
                }
            }
            total = total.add(&term, run)?;
        }
        Ok(total)
    }
}

/// The temporary Stage 3b implementation of the polynomial interface.
/// Stage 3a supplies a proved implementation, not a different reader.
pub(super) struct ReadingPolynomials(pub usize);

impl ReadingAlgebra<Polynomial> for ReadingPolynomials {
    fn constant(&self, value: Gaussian) -> Polynomial {
        Polynomial::constant(self.0, value)
    }

    fn variable(&self, index: usize) -> Option<Polynomial> {
        (index < self.0).then(|| Polynomial::atom(self.0, index))
    }

    fn zero_polynomial(&self, value: &Polynomial) -> bool {
        value.is_zero()
    }

    fn one_polynomial(&self, value: &Polynomial) -> bool {
        value.is_one()
    }

    fn sum(
        &self,
        a: &Polynomial,
        b: &Polynomial,
        run: &Run,
    ) -> Result<Polynomial, ArithmeticError> {
        a.add_in(b, run)
    }

    fn product(
        &self,
        a: &Polynomial,
        b: &Polynomial,
        run: &Run,
    ) -> Result<Option<Polynomial>, ArithmeticError> {
        if a.is_one() {
            Ok(Some(b.clone()))
        } else if b.is_one() {
            Ok(Some(a.clone()))
        } else {
            a.multiply_in(b, run)
        }
    }

    fn natural_power(
        &self,
        a: &Polynomial,
        n: u64,
        run: &Run,
    ) -> Result<Option<Polynomial>, ArithmeticError> {
        a.power_in(n, run)
    }
}

impl RadicalAlgebra<Polynomial> for ReadingPolynomials {
    fn scaled_shift(
        &self,
        coefficient: &Polynomial,
        factor: &Gaussian,
        variable: usize,
        exponent: u32,
        run: &Run,
    ) -> Result<Polynomial, ArithmeticError> {
        run.check()?;
        let mut terms = BTreeMap::new();
        if !factor.is_zero() {
            for (exponents, value) in &coefficient.terms {
                let mut shifted = exponents.clone();
                shifted[variable] = shifted[variable]
                    .checked_add(exponent)
                    .ok_or(ArithmeticError::ExponentOutOfRange)?;
                let value = if factor == &Gaussian::ONE {
                    value.clone()
                } else {
                    value.multiply(factor, run)?
                };
                terms.insert(shifted, value);
            }
        }
        Ok(Polynomial {
            terms,
            width: self.0,
        })
    }
}
