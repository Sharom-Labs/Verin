//! Rational functions of `x` over a field, in lowest terms with a monic
//! denominator.

use crate::error::Result;
use crate::field::Field;
use crate::function_field::lowest_terms;
use crate::polynomial::{self, Polynomial};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fraction<E> {
    numerator: Polynomial<E>,
    denominator: Polynomial<E>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Fraction<E> {
    /// [`Error::NotInvertible`](crate::Error::NotInvertible) for a zero
    /// denominator.
    pub fn new<K: Field<Element = E>>(
        k: &K,
        numerator: Polynomial<E>,
        denominator: Polynomial<E>,
    ) -> Result<Self> {
        let (mut reduced, denominator) = lowest_terms(k, vec![numerator], denominator)?;
        Ok(Fraction {
            numerator: reduced.pop().unwrap_or_else(Polynomial::zero),
            denominator,
        })
    }

    pub fn from_polynomial<K: Field<Element = E>>(k: &K, p: Polynomial<E>) -> Self {
        Fraction {
            numerator: p,
            denominator: Polynomial::one(k),
        }
    }

    pub fn zero<K: Field<Element = E>>(k: &K) -> Self {
        Self::from_polynomial(k, Polynomial::zero())
    }

    pub fn numerator(&self) -> &Polynomial<E> {
        &self.numerator
    }

    /// Monic.
    pub fn denominator(&self) -> &Polynomial<E> {
        &self.denominator
    }

    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    pub fn add<K: Field<Element = E>>(&self, other: &Self, k: &K) -> Result<Self> {
        let numerator = polynomial::add(
            k,
            &polynomial::multiply(k, &self.numerator, &other.denominator)?,
            &polynomial::multiply(k, &other.numerator, &self.denominator)?,
        )?;
        let denominator = polynomial::multiply(k, &self.denominator, &other.denominator)?;
        Self::new(k, numerator, denominator)
    }

    pub fn negate<K: Field<Element = E>>(&self, k: &K) -> Result<Self> {
        Ok(Fraction {
            numerator: polynomial::negate(k, &self.numerator)?,
            denominator: self.denominator.clone(),
        })
    }

    pub fn multiply<K: Field<Element = E>>(&self, other: &Self, k: &K) -> Result<Self> {
        Self::new(
            k,
            polynomial::multiply(k, &self.numerator, &other.numerator)?,
            polynomial::multiply(k, &self.denominator, &other.denominator)?,
        )
    }

    pub fn scale<K: Field<Element = E>>(&self, factor: &E, k: &K) -> Result<Self> {
        Self::new(
            k,
            polynomial::scale(k, &self.numerator, factor)?,
            self.denominator.clone(),
        )
    }

    pub fn inverse<K: Field<Element = E>>(&self, k: &K) -> Result<Self> {
        Self::new(k, self.denominator.clone(), self.numerator.clone())
    }

    pub fn power<K: Field<Element = E>>(&self, exponent: usize, k: &K) -> Result<Self> {
        // Powers of a fraction in lowest terms are in lowest terms.
        Ok(Fraction {
            numerator: polynomial::power(k, &self.numerator, exponent)?,
            denominator: polynomial::power(k, &self.denominator, exponent)?,
        })
    }

    pub fn derivative<K: Field<Element = E>>(&self, k: &K) -> Result<Self> {
        let numerator = polynomial::subtract(
            k,
            &polynomial::multiply(
                k,
                &polynomial::derivative(k, &self.numerator)?,
                &self.denominator,
            )?,
            &polynomial::multiply(
                k,
                &self.numerator,
                &polynomial::derivative(k, &self.denominator)?,
            )?,
        )?;
        let denominator = polynomial::multiply(k, &self.denominator, &self.denominator)?;
        Self::new(k, numerator, denominator)
    }
}
