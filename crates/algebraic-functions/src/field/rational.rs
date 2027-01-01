//! The rationals.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_polynomials::RationalPolynomial;

use super::modular_gcd::modular_gcd;
use super::{BaseField, Field, IntegerRelations, PrimeField};
use crate::constants;
use crate::error::{Error, Result};
use crate::images::rational_reconstruction;
use crate::polynomial::Polynomial;

#[derive(Clone, Copy)]
pub struct RationalField<'r> {
    run: &'r Run,
}

impl<'r> RationalField<'r> {
    pub fn new(run: &'r Run) -> Self {
        RationalField { run }
    }
}

impl Field for RationalField<'_> {
    type Element = Rational;

    fn run(&self) -> &Run {
        self.run
    }

    fn zero(&self) -> Rational {
        Rational::ZERO
    }

    fn one(&self) -> Rational {
        Rational::ONE
    }

    fn integer(&self, value: i64) -> Result<Rational> {
        Ok(Rational::from_integer(Integer::from_i64(value)))
    }

    fn is_zero(&self, a: &Rational) -> bool {
        a.is_zero()
    }

    fn add(&self, a: &Rational, b: &Rational) -> Result<Rational> {
        Ok(a.add(b, self.run)?)
    }

    fn subtract(&self, a: &Rational, b: &Rational) -> Result<Rational> {
        Ok(a.subtract(b, self.run)?)
    }

    fn multiply(&self, a: &Rational, b: &Rational) -> Result<Rational> {
        Ok(a.multiply(b, self.run)?)
    }

    fn negate(&self, a: &Rational) -> Result<Rational> {
        Ok(a.negate())
    }

    fn inverse(&self, a: &Rational) -> Result<Rational> {
        Ok(a.reciprocal()?)
    }

    /// Euclid's algorithm over ℚ swells its coefficients; the polynomial
    /// crate's integer algorithms do not.
    fn faster_gcd(
        &self,
        a: &Polynomial<Rational>,
        b: &Polynomial<Rational>,
    ) -> Result<Option<Polynomial<Rational>>> {
        if a.degree_or_zero().min(b.degree_or_zero()) < 4 {
            return Ok(None);
        }
        let a = RationalPolynomial::new(a.coefficients().to_vec());
        let b = RationalPolynomial::new(b.coefficients().to_vec());
        let (common, _, _) = a.gcd(&b, self.run)?;
        let common = common.make_monic(self.run)?;
        Ok(Some(Polynomial::new(self, common.coefficients().to_vec())))
    }

    fn gcd_over_extension(
        &self,
        modulus: &Polynomial<Rational>,
        a: &Polynomial<Polynomial<Rational>>,
        b: &Polynomial<Polynomial<Rational>>,
    ) -> Result<Option<Polynomial<Polynomial<Rational>>>> {
        modular_gcd(self, modulus, a, b)
    }
}

impl BaseField for RationalField<'_> {
    fn factor(&self, p: &Polynomial<Rational>) -> Result<Vec<Polynomial<Rational>>> {
        if p.is_zero() {
            return Err(Error::InvalidInput("zero has no factorization"));
        }
        let found = RationalPolynomial::new(p.coefficients().to_vec()).factor(self.run)?;
        Ok(found
            .factors
            .iter()
            .filter(|(factor, _)| factor.degree().unwrap_or(0) > 0)
            .map(|(factor, _)| Polynomial::new(self, factor.coefficients().to_vec()))
            .collect())
    }

    fn integer_relations(&self, vectors: &[Vec<Rational>]) -> Result<IntegerRelations<Rational>> {
        constants::integer_relations(vectors, self.run)
    }

    fn as_rational(&self, a: &Rational) -> Option<Rational> {
        Some(a.clone())
    }

    fn letters(&self) -> usize {
        0
    }

    fn image(&self, a: &Rational, field: &PrimeField<'_>, _values: &[u64]) -> Result<Option<u64>> {
        field.reduce(a)
    }

    fn reconstruct(&self, residue: &Integer, modulus: &Integer) -> Result<Option<Rational>> {
        rational_reconstruction(residue, modulus, self.run)?
            .map(|(above, below)| Ok(Rational::new(above, below, self.run)?))
            .transpose()
    }
}
