//! The rationals.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_polynomials::RationalPolynomial;

use super::Field;
use crate::error::Result;
use crate::polynomial::Polynomial;

#[derive(Clone, Copy)]
pub struct RationalField<'r> {
    run: &'r Run,
}

impl<'r> RationalField<'r> {
    pub fn new(run: &'r Run) -> Self {
        RationalField { run }
    }

    /// The run, for as long as the caller holds it.
    pub(crate) fn shared_run(&self) -> &'r Run {
        self.run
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
}
