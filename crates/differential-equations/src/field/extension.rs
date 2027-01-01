//! A simple algebraic extension `K[t]/(q)` of a field `K`, `q` monic and
//! irreducible over `K` (a reducible `q` is found when some element has no
//! inverse: [`super::not_a_field`]). Elements are polynomials in `t` of
//! degree below `deg q`.

use verin_kernel::{Ctx, Error, Rational};

use super::{ConstantField, Field, FunctionField, factor_square_free_parts, not_a_field};
use crate::polynomial::{self, Polynomial};

pub struct ExtensionField<'b, K: Field> {
    pub base: &'b K,
    /// Monic, of degree at least 1.
    pub modulus: Polynomial<K::Element>,
}

impl<'b, K: Field> ExtensionField<'b, K> {
    pub fn new(base: &'b K, modulus: &Polynomial<K::Element>) -> Result<Self, Error> {
        Ok(ExtensionField {
            base,
            modulus: polynomial::monic(base, modulus)?,
        })
    }

    /// The generator `t` (for a modulus of degree 1, its root).
    pub fn generator(&self) -> Result<Polynomial<K::Element>, Error> {
        let t = Polynomial::monomial(self.base, self.base.one(), 1);
        self.reduce(&t)
    }

    /// The element `c` of `K`.
    pub fn embed(&self, c: &K::Element) -> Polynomial<K::Element> {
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

/// The most shifts tried for a square-free norm. Only finitely many fail,
/// at most one for each pair of conjugates of two roots.
const SHIFTS: i64 = 200;

impl<K: ConstantField> ConstantField for ExtensionField<'_, K> {
    /// Trager's algorithm: for a square-free `f` over `K(t)` and an integer
    /// `s` for which the norm `N(x)` of `f(x - s t)` is square-free, the
    /// factors of `f(x - s t)` are its gcds with the factors of `N` over `K`.
    ///
    /// B. M. Trager, Algebraic factoring and rational function integration,
    /// SYMSAC 1976, 219-226.
    fn factor(
        &self,
        p: &Polynomial<Self::Element>,
    ) -> Result<Vec<(Polynomial<Self::Element>, usize)>, Error> {
        factor_square_free_parts(self, p, |part| self.factor_square_free(part))
    }

    fn rational_value(&self, a: &Self::Element) -> Option<Rational> {
        match a.coefficients() {
            [] => Some(Rational::ZERO),
            [value] => self.base.rational_value(value),
            _ => None,
        }
    }
}

impl<K: ConstantField> ExtensionField<'_, K> {
    fn factor_square_free(
        &self,
        f: &Polynomial<Polynomial<K::Element>>,
    ) -> Result<Vec<Polynomial<Polynomial<K::Element>>>, Error> {
        let k = self.base;
        let generator = self.generator()?;
        for shift in 0..SHIFTS {
            self.check()?;
            let by = self.multiply(&generator, &self.integer(-shift)?)?;
            let shifted = polynomial::translate(self, f, &by)?;
            let norm = self.norm(&shifted)?;
            let common = polynomial::gcd(k, &norm, &polynomial::derivative(k, &norm)?)?;
            if common.degree_or_zero() > 0 {
                continue;
            }
            let pieces = k.factor(&norm)?;
            if pieces.len() == 1 {
                return Ok(vec![f.clone()]);
            }
            let back = self.negate(&by)?;
            let mut factors = Vec::with_capacity(pieces.len());
            for (piece, _) in pieces {
                let lifted = polynomial::map(k, self, &piece, |c| Ok(self.embed(c)))?;
                let factor = polynomial::gcd(self, &shifted, &lifted)?;
                factors.push(polynomial::translate(self, &factor, &back)?);
            }
            return Ok(factors);
        }
        Err(crate::internal("no shift gives a square-free norm"))
    }

    /// For an irreducible `factor`, a shift `s` and the minimal polynomial
    /// over `K` of `T + s t`, `T` a root of `factor`: the norm of
    /// `factor(x - s t)`, which is irreducible when it is square-free.
    pub(crate) fn primitive_element(
        &self,
        factor: &Polynomial<Polynomial<K::Element>>,
    ) -> Result<(Polynomial<K::Element>, i64), Error> {
        let k = self.base;
        let generator = self.generator()?;
        for shift in 0..SHIFTS {
            self.check()?;
            let by = self.multiply(&generator, &self.integer(-shift)?)?;
            let norm = self.norm(&polynomial::translate(self, factor, &by)?)?;
            let common = polynomial::gcd(k, &norm, &polynomial::derivative(k, &norm)?)?;
            if common.degree_or_zero() == 0 {
                return Ok((polynomial::monic(k, &norm)?, shift));
            }
        }
        Err(crate::internal("no shift gives a square-free norm"))
    }

    /// The norm of `f(x)` from `K(t)[x]` to `K[x]`: the resultant in `t` of
    /// the modulus and `f`.
    fn norm(
        &self,
        f: &Polynomial<Polynomial<K::Element>>,
    ) -> Result<Polynomial<K::Element>, Error> {
        let k = self.base;
        let functions = FunctionField::new(k);
        // `f` as a polynomial in `t` with coefficients in `K[x]`.
        let size = self.modulus.degree_or_zero();
        let mut by_generator = Vec::with_capacity(size);
        for power in 0..size {
            let coefficients = f
                .coefficients()
                .iter()
                .map(|c| c.coefficient(k, power))
                .collect();
            by_generator.push(functions.polynomial(&Polynomial::new(k, coefficients)));
        }
        let f = Polynomial::new(&functions, by_generator);
        let modulus = polynomial::map(k, &functions, &self.modulus, |c| Ok(functions.constant(c)))?;
        let norm = polynomial::resultant(&functions, &modulus, &f)?;
        if norm.denominator.degree_or_zero() > 0 {
            return Err(crate::internal("a norm is not a polynomial"));
        }
        Ok(norm.numerator)
    }

    /// `Σ a(t)/(x - t)` over the roots `t` of the modulus, a rational
    /// function over `K`: `(a q' mod q)(x) / q(x)` by Lagrange's formula.
    pub fn sum_over_conjugates(
        &self,
        a: &Polynomial<K::Element>,
    ) -> Result<super::Fraction<K::Element>, Error> {
        let k = self.base;
        let slope = polynomial::derivative(k, &self.modulus)?;
        let product = polynomial::multiply(k, a, &slope)?;
        let (_, numerator) = polynomial::divide_with_remainder(k, &product, &self.modulus)?;
        FunctionField::new(k).fraction(&numerator, &self.modulus)
    }

    /// `Σ a(t)` over the roots `t` of the modulus.
    pub fn trace(&self, a: &Polynomial<K::Element>) -> Result<K::Element, Error> {
        // The coefficient of 1/x at infinity of `Σ a(t)/(x - t)`.
        let sum = self.sum_over_conjugates(a)?;
        let k = self.base;
        let gap = sum.denominator.degree_or_zero();
        Ok(match gap.checked_sub(1) {
            Some(power) => sum.numerator.coefficient(k, power),
            None => k.zero(),
        })
    }
}
