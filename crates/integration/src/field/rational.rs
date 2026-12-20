//! The rationals.

use verin_kernel::{Ctx, Error, Integer, Rational};
use verin_polynomials::RationalPolynomial;

use super::Field;
use crate::polynomial::Polynomial;

pub(crate) struct RationalField<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
}

impl Field for RationalField<'_, '_> {
    type Element = Rational;

    fn ctx(&self) -> &Ctx<'_> {
        self.ctx
    }

    fn zero(&self) -> Rational {
        Rational::ZERO
    }

    fn one(&self) -> Rational {
        Rational::ONE
    }

    fn integer(&self, value: i64) -> Result<Rational, Error> {
        Ok(Rational::from_integer(Integer::from_i64(value)))
    }

    fn is_zero(&self, a: &Rational) -> bool {
        a.is_zero()
    }

    fn add(&self, a: &Rational, b: &Rational) -> Result<Rational, Error> {
        Ok(a.add(b, self.ctx.run())?)
    }

    fn subtract(&self, a: &Rational, b: &Rational) -> Result<Rational, Error> {
        Ok(a.subtract(b, self.ctx.run())?)
    }

    fn multiply(&self, a: &Rational, b: &Rational) -> Result<Rational, Error> {
        Ok(a.multiply(b, self.ctx.run())?)
    }

    fn negate(&self, a: &Rational) -> Result<Rational, Error> {
        Ok(a.negate())
    }

    fn inverse(&self, a: &Rational) -> Result<Rational, Error> {
        Ok(a.reciprocal()?)
    }

    fn faster_gcd(
        &self,
        a: &Polynomial<Rational>,
        b: &Polynomial<Rational>,
    ) -> Result<Option<Polynomial<Rational>>, Error> {
        if a.degree_or_zero().min(b.degree_or_zero()) < 8 {
            return Ok(None);
        }
        // Short monomial/binomial pairs can cancel in one or two Euclidean
        // steps. Avoid preparing two primitive integer forms for them.
        let short_binomial = |p: &Polynomial<Rational>| {
            p.degree_or_zero() <= 32
                && p.coefficients()
                    .iter()
                    .filter(|c| !c.is_zero())
                    .take(3)
                    .count()
                    < 3
        };
        if short_binomial(a) && short_binomial(b) {
            return Ok(None);
        }
        let a = RationalPolynomial::new(a.coefficients().to_vec());
        let b = RationalPolynomial::new(b.coefficients().to_vec());
        let (g, _, _) = a.gcd(&b, self.ctx.run()).map_err(crate::polynomial_error)?;
        Ok(Some(Polynomial::new(self, g.coefficients().to_vec())))
    }
}
