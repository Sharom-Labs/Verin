//! A simple algebraic extension `K[t]/(q)` of a field `K`, `q` monic and
//! irreducible over `K` (a reducible `q` is found when some element has no
//! inverse: [`super::not_a_field`]). Elements are polynomials in `t` of
//! degree below `deg q`.

use verin_kernel::{Ctx, Error};

use super::{Field, not_a_field};
use crate::polynomial::{self, Polynomial};

pub(crate) struct ExtensionField<'b, K: Field> {
    pub(crate) base: &'b K,
    /// Monic, of degree at least 1.
    pub(crate) modulus: Polynomial<K::Element>,
}

impl<'b, K: Field> ExtensionField<'b, K> {
    pub(crate) fn new(base: &'b K, modulus: &Polynomial<K::Element>) -> Result<Self, Error> {
        Ok(ExtensionField {
            base,
            modulus: polynomial::monic(base, modulus)?,
        })
    }

    /// The generator `t` (for a modulus of degree 1, its root).
    pub(crate) fn generator(&self) -> Result<Polynomial<K::Element>, Error> {
        let t = Polynomial::monomial(self.base, self.base.one(), 1);
        self.reduce(&t)
    }

    /// The element `c` of `K`.
    pub(crate) fn embed(&self, c: &K::Element) -> Polynomial<K::Element> {
        Polynomial::constant(self.base, c.clone())
    }

    fn reduce(&self, a: &Polynomial<K::Element>) -> Result<Polynomial<K::Element>, Error> {
        if a.degree_or_zero() < self.modulus.degree_or_zero() {
            return Ok(a.clone());
        }
        Ok(polynomial::divide_with_remainder(self.base, a, &self.modulus)?.1)
    }
}

impl<K: Field> Field for ExtensionField<'_, K> {
    type Element = Polynomial<K::Element>;

    fn ctx(&self) -> &Ctx<'_> {
        self.base.ctx()
    }

    fn zero(&self) -> Self::Element {
        Polynomial::zero()
    }

    fn one(&self) -> Self::Element {
        Polynomial::constant(self.base, self.base.one())
    }

    fn integer(&self, value: i64) -> Result<Self::Element, Error> {
        Ok(Polynomial::constant(self.base, self.base.integer(value)?))
    }

    fn is_zero(&self, a: &Self::Element) -> bool {
        a.is_zero()
    }

    fn add(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element, Error> {
        polynomial::add(self.base, a, b)
    }

    fn subtract(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element, Error> {
        polynomial::subtract(self.base, a, b)
    }

    fn multiply(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element, Error> {
        self.reduce(&polynomial::multiply(self.base, a, b)?)
    }

    fn negate(&self, a: &Self::Element) -> Result<Self::Element, Error> {
        polynomial::negate(self.base, a)
    }

    fn inverse(&self, a: &Self::Element) -> Result<Self::Element, Error> {
        if a.is_zero() {
            return Err(not_a_field());
        }
        let (s, g) = polynomial::half_extended_gcd(self.base, a, &self.modulus)?;
        if g.degree_or_zero() != 0 {
            return Err(not_a_field());
        }
        Ok(s)
    }
}
