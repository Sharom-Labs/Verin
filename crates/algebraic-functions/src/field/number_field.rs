//! A number field `ℚ[s]/(q)`, `q` monic and irreducible over ℚ. Elements
//! are polynomials in `s` of degree below `deg q`. `ℚ` itself is the case
//! `q = s`.

use verin_arithmetic::Rational;
use verin_execution::Run;

use super::{Field, RationalField};
use crate::error::{Error, Result};
use crate::fraction::Fraction;
use crate::polynomial::{self, Polynomial};

#[derive(Clone)]
pub struct NumberField<'r> {
    rationals: RationalField<'r>,
    modulus: Polynomial<Rational>,
}

impl<'r> NumberField<'r> {
    /// The caller vouches that `modulus` is irreducible; with a reducible
    /// one, some inverse fails with [`Error::NotInvertible`].
    pub fn new(rationals: RationalField<'r>, modulus: &Polynomial<Rational>) -> Result<Self> {
        if modulus.degree_or_zero() == 0 {
            return Err(Error::InvalidInput("a field's modulus is constant"));
        }
        Ok(NumberField {
            modulus: polynomial::monic(&rationals, modulus)?,
            rationals,
        })
    }

    /// ℚ as a number field of degree 1.
    pub fn rational(rationals: RationalField<'r>) -> Self {
        NumberField {
            modulus: Polynomial::monomial(&rationals, Rational::ONE, 1),
            rationals,
        }
    }

    pub fn rationals(&self) -> &RationalField<'r> {
        &self.rationals
    }

    /// Monic.
    pub fn modulus(&self) -> &Polynomial<Rational> {
        &self.modulus
    }

    /// The degree over ℚ.
    pub fn degree(&self) -> usize {
        self.modulus.degree_or_zero()
    }

    /// The root `s` of the modulus.
    pub fn generator(&self) -> Result<Polynomial<Rational>> {
        self.reduce(&Polynomial::monomial(&self.rationals, Rational::ONE, 1))
    }

    pub fn embed(&self, value: &Rational) -> Polynomial<Rational> {
        Polynomial::constant(&self.rationals, value.clone())
    }

    /// A polynomial over ℚ as one over this field.
    pub fn embed_polynomial(&self, p: &Polynomial<Rational>) -> Polynomial<Polynomial<Rational>> {
        Polynomial::new(
            self,
            p.coefficients().iter().map(|c| self.embed(c)).collect(),
        )
    }

    /// A rational function over ℚ as one over this field.
    pub fn embed_fraction(&self, c: &Fraction<Rational>) -> Result<Fraction<Polynomial<Rational>>> {
        Fraction::new(
            self,
            self.embed_polynomial(c.numerator()),
            self.embed_polynomial(c.denominator()),
        )
    }

    /// The element `p(s)`.
    pub fn reduce(&self, p: &Polynomial<Rational>) -> Result<Polynomial<Rational>> {
        if p.degree_or_zero() < self.modulus.degree_or_zero() {
            return Ok(p.clone());
        }
        polynomial::remainder(&self.rationals, p, &self.modulus)
    }
}

impl Field for NumberField<'_> {
    type Element = Polynomial<Rational>;

    fn run(&self) -> &Run {
        self.rationals.run()
    }

    fn zero(&self) -> Self::Element {
        Polynomial::zero()
    }

    fn one(&self) -> Self::Element {
        self.embed(&Rational::ONE)
    }

    fn integer(&self, value: i64) -> Result<Self::Element> {
        Ok(self.embed(&self.rationals.integer(value)?))
    }

    fn is_zero(&self, a: &Self::Element) -> bool {
        a.is_zero()
    }

    fn add(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        polynomial::add(&self.rationals, a, b)
    }

    fn subtract(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        polynomial::subtract(&self.rationals, a, b)
    }

    fn multiply(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        self.reduce(&polynomial::multiply(&self.rationals, a, b)?)
    }

    fn negate(&self, a: &Self::Element) -> Result<Self::Element> {
        polynomial::negate(&self.rationals, a)
    }

    fn inverse(&self, a: &Self::Element) -> Result<Self::Element> {
        polynomial::inverse_modulo(&self.rationals, a, &self.modulus)
    }
}
