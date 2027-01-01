//! A simple algebraic extension `K[s]/(q)` of a field, `q` monic and
//! irreducible over `K`. Elements are polynomials in `s` of degree below
//! `deg q`. `K` itself is the case `q = s`.

use verin_execution::Run;

use super::{Field, RationalField};
use crate::error::{Error, Result};
use crate::fraction::Fraction;
use crate::polynomial::{self, Polynomial};

#[derive(Clone)]
pub struct AlgebraicExtension<K: Field> {
    base: K,
    modulus: Polynomial<K::Element>,
}

/// An algebraic number field.
pub type NumberField<'r> = AlgebraicExtension<RationalField<'r>>;

impl<K: Field> AlgebraicExtension<K> {
    /// The caller vouches that `modulus` is irreducible; with a reducible
    /// one, some inverse fails with [`Error::NotInvertible`].
    pub fn new(base: K, modulus: &Polynomial<K::Element>) -> Result<Self> {
        if modulus.degree_or_zero() == 0 {
            return Err(Error::InvalidInput("a field's modulus is constant"));
        }
        Ok(AlgebraicExtension {
            modulus: polynomial::monic(&base, modulus)?,
            base,
        })
    }

    /// `base` itself as an extension of degree 1.
    pub fn trivial(base: K) -> Self {
        AlgebraicExtension {
            modulus: Polynomial::monomial(&base, base.one(), 1),
            base,
        }
    }

    pub fn base(&self) -> &K {
        &self.base
    }

    /// Monic.
    pub fn modulus(&self) -> &Polynomial<K::Element> {
        &self.modulus
    }

    /// The degree over the base.
    pub fn degree(&self) -> usize {
        self.modulus.degree_or_zero()
    }

    /// The root `s` of the modulus.
    pub fn generator(&self) -> Result<Polynomial<K::Element>> {
        self.reduce(&Polynomial::monomial(&self.base, self.base.one(), 1))
    }

    pub fn embed(&self, value: &K::Element) -> Polynomial<K::Element> {
        Polynomial::constant(&self.base, value.clone())
    }

    /// A polynomial over the base as one over this field.
    pub fn embed_polynomial(
        &self,
        p: &Polynomial<K::Element>,
    ) -> Polynomial<Polynomial<K::Element>> {
        Polynomial::new(
            self,
            p.coefficients().iter().map(|c| self.embed(c)).collect(),
        )
    }

    /// A rational function over the base as one over this field.
    pub fn embed_fraction(
        &self,
        c: &Fraction<K::Element>,
    ) -> Result<Fraction<Polynomial<K::Element>>> {
        Fraction::new(
            self,
            self.embed_polynomial(c.numerator()),
            self.embed_polynomial(c.denominator()),
        )
    }

    /// The element `p(s)`.
    pub fn reduce(&self, p: &Polynomial<K::Element>) -> Result<Polynomial<K::Element>> {
        if p.degree_or_zero() < self.modulus.degree_or_zero() {
            return Ok(p.clone());
        }
        polynomial::remainder(&self.base, p, &self.modulus)
    }

    /// The norm over the base: `res(q, a)` for the monic modulus `q`.
    pub fn norm(&self, a: &Polynomial<K::Element>) -> Result<K::Element> {
        polynomial::resultant(&self.base, &self.modulus, a)
    }
}

impl<K: Field> Field for AlgebraicExtension<K> {
    type Element = Polynomial<K::Element>;

    fn run(&self) -> &Run {
        self.base.run()
    }

    fn zero(&self) -> Self::Element {
        Polynomial::zero()
    }

    fn one(&self) -> Self::Element {
        self.embed(&self.base.one())
    }

    fn integer(&self, value: i64) -> Result<Self::Element> {
        Ok(self.embed(&self.base.integer(value)?))
    }

    fn is_zero(&self, a: &Self::Element) -> bool {
        a.is_zero()
    }

    fn add(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        polynomial::add(&self.base, a, b)
    }

    fn subtract(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        polynomial::subtract(&self.base, a, b)
    }

    fn multiply(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        self.reduce(&polynomial::multiply(&self.base, a, b)?)
    }

    fn negate(&self, a: &Self::Element) -> Result<Self::Element> {
        polynomial::negate(&self.base, a)
    }

    fn inverse(&self, a: &Self::Element) -> Result<Self::Element> {
        polynomial::inverse_modulo(&self.base, a, &self.modulus)
    }

    fn faster_gcd(
        &self,
        a: &Polynomial<Self::Element>,
        b: &Polynomial<Self::Element>,
    ) -> Result<Option<Polynomial<Self::Element>>> {
        if self.degree() > 1 {
            return self.base.gcd_over_extension(&self.modulus, a, b);
        }
        // The base itself, whose own algorithm swells no coefficients.
        let constant = |p: &Polynomial<Self::Element>| {
            let coefficients = p.coefficients().iter();
            let values = coefficients.map(|c| c.coefficient(&self.base, 0)).collect();
            Polynomial::new(&self.base, values)
        };
        let common = polynomial::gcd(&self.base, &constant(a), &constant(b))?;
        Ok(Some(self.embed_polynomial(&common)))
    }
}
