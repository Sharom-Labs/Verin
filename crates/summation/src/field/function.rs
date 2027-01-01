//! Rational functions `K(x)` of the independent variable over a field of
//! constants `K`, in lowest terms with a monic denominator.

use verin_kernel::{Ctx, Error};

use super::Field;
use crate::polynomial::{self, Polynomial};

#[derive(Clone, Debug, PartialEq)]
pub struct Fraction<E> {
    pub numerator: Polynomial<E>,
    /// Monic, coprime to the numerator.
    pub denominator: Polynomial<E>,
}

pub struct FunctionField<'b, K: Field> {
    pub constants: &'b K,
}

impl<'b, K: Field> FunctionField<'b, K> {
    pub fn new(constants: &'b K) -> Self {
        FunctionField { constants }
    }

    /// `numerator / denominator` in lowest terms; `denominator` nonzero.
    pub fn fraction(
        &self,
        numerator: &Polynomial<K::Element>,
        denominator: &Polynomial<K::Element>,
    ) -> Result<Fraction<K::Element>, Error> {
        let k = self.constants;
        if denominator.is_zero() {
            return Err(crate::internal("a rational function with denominator zero"));
        }
        if numerator.is_zero() {
            return Ok(self.zero());
        }
        let common = polynomial::gcd(k, numerator, denominator)?;
        let (numerator, denominator) = if common.degree_or_zero() == 0 {
            (numerator.clone(), denominator.clone())
        } else {
            (
                polynomial::divide_with_remainder(k, numerator, &common)?.0,
                polynomial::divide_with_remainder(k, denominator, &common)?.0,
            )
        };
        let lead = denominator.leading_coefficient(k);
        if k.is_one(&lead) {
            return Ok(Fraction {
                numerator,
                denominator,
            });
        }
        let inverse = k.inverse(&lead)?;
        Ok(Fraction {
            numerator: polynomial::scale(k, &numerator, &inverse)?,
            denominator: polynomial::scale(k, &denominator, &inverse)?,
        })
    }

    pub fn polynomial(&self, p: &Polynomial<K::Element>) -> Fraction<K::Element> {
        Fraction {
            numerator: p.clone(),
            denominator: Polynomial::constant(self.constants, self.constants.one()),
        }
    }

    pub fn constant(&self, value: &K::Element) -> Fraction<K::Element> {
        self.polynomial(&Polynomial::constant(self.constants, value.clone()))
    }

    /// The independent variable.
    pub fn variable(&self) -> Fraction<K::Element> {
        self.polynomial(&Polynomial::monomial(
            self.constants,
            self.constants.one(),
            1,
        ))
    }

    pub fn scale(
        &self,
        a: &Fraction<K::Element>,
        by: &K::Element,
    ) -> Result<Fraction<K::Element>, Error> {
        if self.constants.is_zero(by) {
            return Ok(self.zero());
        }
        Ok(Fraction {
            numerator: polynomial::scale(self.constants, &a.numerator, by)?,
            denominator: a.denominator.clone(),
        })
    }

    pub fn derivative(&self, a: &Fraction<K::Element>) -> Result<Fraction<K::Element>, Error> {
        let k = self.constants;
        let left =
            polynomial::multiply(k, &polynomial::derivative(k, &a.numerator)?, &a.denominator)?;
        let right =
            polynomial::multiply(k, &a.numerator, &polynomial::derivative(k, &a.denominator)?)?;
        self.fraction(
            &polynomial::subtract(k, &left, &right)?,
            &polynomial::multiply(k, &a.denominator, &a.denominator)?,
        )
    }

    /// `a'/a` of a nonzero `a`.
    pub fn logarithmic_derivative(
        &self,
        a: &Fraction<K::Element>,
    ) -> Result<Fraction<K::Element>, Error> {
        self.divide(&self.derivative(a)?, a)
    }

    pub fn power(
        &self,
        a: &Fraction<K::Element>,
        exponent: i64,
    ) -> Result<Fraction<K::Element>, Error> {
        let size = u32::try_from(exponent.unsigned_abs())
            .map_err(|_| crate::internal("an exponent is too large"))?;
        let k = self.constants;
        let raised = Fraction {
            numerator: polynomial::power(k, &a.numerator, size)?,
            denominator: polynomial::power(k, &a.denominator, size)?,
        };
        if exponent < 0 {
            self.inverse(&raised)
        } else {
            Ok(raised)
        }
    }

    /// The value of a fraction that does not depend on the variable.
    pub fn constant_value(&self, a: &Fraction<K::Element>) -> Option<K::Element> {
        (a.numerator.degree_or_zero() == 0 && a.denominator.degree_or_zero() == 0)
            .then(|| a.numerator.coefficient(self.constants, 0))
    }
}

impl<K: Field> Field for FunctionField<'_, K> {
    type Element = Fraction<K::Element>;

    fn ctx(&self) -> &Ctx<'_> {
        self.constants.ctx()
    }

    fn zero(&self) -> Self::Element {
        self.polynomial(&Polynomial::zero())
    }

    fn one(&self) -> Self::Element {
        self.constant(&self.constants.one())
    }

    fn integer(&self, value: i64) -> Result<Self::Element, Error> {
        Ok(self.constant(&self.constants.integer(value)?))
    }

    fn is_zero(&self, a: &Self::Element) -> bool {
        a.numerator.is_zero()
    }

    fn add(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element, Error> {
        if a.numerator.is_zero() {
            return Ok(b.clone());
        }
        if b.numerator.is_zero() {
            return Ok(a.clone());
        }
        let k = self.constants;
        if a.denominator == b.denominator {
            return self.fraction(
                &polynomial::add(k, &a.numerator, &b.numerator)?,
                &a.denominator,
            );
        }
        self.fraction(
            &polynomial::add(
                k,
                &polynomial::multiply(k, &a.numerator, &b.denominator)?,
                &polynomial::multiply(k, &b.numerator, &a.denominator)?,
            )?,
            &polynomial::multiply(k, &a.denominator, &b.denominator)?,
        )
    }

    fn subtract(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element, Error> {
        self.add(a, &self.negate(b)?)
    }

    fn multiply(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element, Error> {
        let k = self.constants;
        self.fraction(
            &polynomial::multiply(k, &a.numerator, &b.numerator)?,
            &polynomial::multiply(k, &a.denominator, &b.denominator)?,
        )
    }

    fn negate(&self, a: &Self::Element) -> Result<Self::Element, Error> {
        Ok(Fraction {
            numerator: polynomial::negate(self.constants, &a.numerator)?,
            denominator: a.denominator.clone(),
        })
    }

    fn inverse(&self, a: &Self::Element) -> Result<Self::Element, Error> {
        if a.numerator.is_zero() {
            return Err(crate::internal("a rational function inverted at zero"));
        }
        self.fraction(&a.denominator, &a.numerator)
    }
}
