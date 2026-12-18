//! The rationals.

use verin_kernel::{Ctx, Error, Integer, Rational};

use super::Field;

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
}
