//! Real forms of the logarithms of an integral.
//!
//! The constants are a splitting field `L` of polynomials over ℚ, so its
//! embeddings are all real or all not. With real ones each logarithm has a
//! real coefficient and, where the algebraic functions are real, a real
//! argument. This module treats `L = ℚ(√−d)`, `d > 0`.

use verin_arithmetic::Rational;

use crate::algebra::{Algebra, MonomialCoordinates};
use crate::error::Result;
use crate::field::{Field, RationalField};
use crate::fraction::Fraction;
use crate::model::AlgebraicIntegrand;
use crate::outcome::ElementaryIntegral;
use crate::polynomial::{self, Polynomial};

/// `Σ coefficient · log argument + Σ coefficient · √d · arctan(√d · numerator
/// / denominator)`, all over ℚ.
#[derive(Clone, Debug)]
pub struct RealLogarithms {
    /// `d`, positive.
    pub radicand: Rational,
    pub logarithms: Vec<(Rational, MonomialCoordinates<Rational>)>,
    pub arctangents: Vec<Arctangent>,
}

#[derive(Clone, Debug)]
pub struct Arctangent {
    pub coefficient: Rational,
    pub numerator: MonomialCoordinates<Rational>,
    /// Not zero as an element. Where it vanishes as a function the
    /// arctangent jumps.
    pub denominator: MonomialCoordinates<Rational>,
}

/// The real part of the logarithms, when their constants are an imaginary
/// quadratic field, and `None` otherwise.
///
/// With `w = √d`, `u = A + i w B`, and `c = α + i w γ` the real part of
/// `c log u` is `(α/2) log(A² + d B²) − γ w arctan(w B/A)` up to a constant
/// where `A ≠ 0`. The derivative of this is `(c u′/u + its conjugate)/2` as
/// an identity of the algebra, and the integrand is equal to its conjugate.
pub fn real_logarithms(
    k: &RationalField<'_>,
    integrand: &AlgebraicIntegrand,
    integral: &ElementaryIntegral<'_>,
) -> Result<Option<RealLogarithms>> {
    let modulus = integral.constants.modulus();
    if modulus.degree() != Some(2) {
        return Ok(None);
    }
    // s² + p s + q = 0: s = −p/2 + √(p²/4 − q).
    let half = k.inverse(&k.integer(2)?)?;
    let center = k.negate(&k.multiply(&modulus.coefficient(k, 1), &half)?)?;
    let radicand = k.subtract(&modulus.coefficient(k, 0), &k.multiply(&center, &center)?)?;
    if radicand.signum() <= 0 {
        return Ok(None);
    }
    let parts = Parts {
        k,
        center,
        radicand: radicand.clone(),
    };
    let algebra = Algebra::new(k, &integrand.extensions)?;
    let mut result = RealLogarithms {
        radicand,
        logarithms: Vec::new(),
        arctangents: Vec::new(),
    };
    for term in &integral.logarithms {
        let (alpha, gamma) = parts.of_constant(&term.coefficient)?;
        let mut real = Vec::with_capacity(term.argument.len());
        let mut imaginary = Vec::with_capacity(term.argument.len());
        for c in &term.argument {
            let (a, b) = parts.of_fraction(c)?;
            real.push(a);
            imaginary.push(b);
        }
        if !alpha.is_zero() {
            let mut norm = algebra.multiply(k, &real, &real)?;
            let square = algebra.multiply(k, &imaginary, &imaginary)?;
            for (slot, c) in norm.iter_mut().zip(&square) {
                *slot = slot.add(&c.scale(&result.radicand, k)?, k)?;
            }
            result.logarithms.push((k.multiply(&alpha, &half)?, norm));
        }
        // A constant argument of u contributes a constant.
        let vanishes = |values: &[Fraction<Rational>]| values.iter().all(Fraction::is_zero);
        if !gamma.is_zero() && !vanishes(&real) && !vanishes(&imaginary) {
            result.arctangents.push(Arctangent {
                coefficient: k.negate(&gamma)?,
                numerator: imaginary,
                denominator: real,
            });
        }
    }
    Ok(Some(result))
}

/// Splitting along `1, √−d`, where `s = center + √−d`.
struct Parts<'a, 'r> {
    k: &'a RationalField<'r>,
    center: Rational,
    radicand: Rational,
}

impl Parts<'_, '_> {
    fn of_constant(&self, c: &Polynomial<Rational>) -> Result<(Rational, Rational)> {
        let k = self.k;
        let slope = c.coefficient(k, 1);
        let shifted = k.multiply(&slope, &self.center)?;
        Ok((k.add(&c.coefficient(k, 0), &shifted)?, slope))
    }

    fn of_polynomial(
        &self,
        p: &Polynomial<Polynomial<Rational>>,
    ) -> Result<(Polynomial<Rational>, Polynomial<Rational>)> {
        let mut real = Vec::with_capacity(p.coefficients().len());
        let mut imaginary = Vec::with_capacity(p.coefficients().len());
        for c in p.coefficients() {
            let (a, b) = self.of_constant(c)?;
            real.push(a);
            imaginary.push(b);
        }
        Ok((
            Polynomial::new(self.k, real),
            Polynomial::new(self.k, imaginary),
        ))
    }

    /// `(a + b √−d)/(e + f √−d)` through the conjugate of the denominator.
    fn of_fraction(
        &self,
        c: &Fraction<Polynomial<Rational>>,
    ) -> Result<(Fraction<Rational>, Fraction<Rational>)> {
        let k = self.k;
        let (a, b) = self.of_polynomial(c.numerator())?;
        let (e, f) = self.of_polynomial(c.denominator())?;
        let product =
            |x: &Polynomial<Rational>, y: &Polynomial<Rational>| polynomial::multiply(k, x, y);
        let weighted = |x: &Polynomial<Rational>, y: &Polynomial<Rational>| {
            polynomial::scale(k, &polynomial::multiply(k, x, y)?, &self.radicand)
        };
        let below = polynomial::add(k, &product(&e, &e)?, &weighted(&f, &f)?)?;
        let real = polynomial::add(k, &product(&a, &e)?, &weighted(&b, &f)?)?;
        let imaginary = polynomial::subtract(k, &product(&b, &e)?, &product(&a, &f)?)?;
        Ok((
            Fraction::new(k, real, below.clone())?,
            Fraction::new(k, imaginary, below)?,
        ))
    }
}
