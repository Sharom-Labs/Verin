//! Real forms of the logarithms of an integral.
//!
//! The constants are a splitting field `L` of polynomials over ℚ, so its
//! embeddings are all real or all not. With real ones each logarithm has a
//! real coefficient and, where the algebraic functions are real, a real
//! argument. This module treats the other case, where `L = F(δ)` for a
//! field `F` with a real embedding and `δ² = −d` with `d > 0`. Letters stand
//! for real numbers.

mod conjugation;

use crate::algebra::{Algebra, MonomialCoordinates, over_common_denominator};
use crate::certificate::{Cleared, cleared};
use crate::error::Result;
use crate::field::{AlgebraicExtension, BaseField, Field};
use crate::fraction::Fraction;
use crate::model::AlgebraicIntegrand;
use crate::outcome::ElementaryIntegral;
use crate::polynomial::{self, Pair, Polynomial};

use conjugation::Conjugation;

/// `Σ coefficient · log argument + Σ coefficient · √d · arctan(√d · numerator
/// / denominator)`, all over the field `reals`.
///
/// Its generator may be **any real root** of its modulus: the derivative is
/// the integrand for each, and `d` is positive for each. A root that is not
/// real won't do.
#[derive(Clone)]
pub struct RealLogarithms<K: Field> {
    pub reals: AlgebraicExtension<K>,
    /// `d`.
    pub radicand: Polynomial<K::Element>,
    /// The arguments are sums of squares: not negative where the algebraic
    /// functions are real.
    pub logarithms: Vec<RealLogarithm<K::Element>>,
    pub arctangents: Vec<Arctangent<K::Element>>,
}

/// A coefficient and an argument.
pub type RealLogarithm<E> = (Polynomial<E>, MonomialCoordinates<Polynomial<E>>);

#[derive(Clone, Debug)]
pub struct Arctangent<E> {
    pub coefficient: Polynomial<E>,
    pub numerator: MonomialCoordinates<Polynomial<E>>,
    /// Not zero as an element. Where it vanishes as a function the
    /// arctangent jumps.
    pub denominator: MonomialCoordinates<Polynomial<E>>,
}

/// The real part of the logarithms, when their constants are a normal field
/// without real embeddings, and `None` otherwise.
///
/// With `w = √d`, `δ = i w`, `u = A + i w B`, and `c = α + i w γ` the real
/// part of `c log u` is `(α/2) log(A² + d B²) − γ w arctan(w B/A)` up to a
/// constant where `A ≠ 0`. The derivative of this is `(c u′/u + its
/// conjugate)/2` as an identity of the algebra, and the integrand is equal to
/// its conjugate.
pub fn real_logarithms<K: BaseField>(
    k: &K,
    integrand: &AlgebraicIntegrand<K::Element>,
    integral: &ElementaryIntegral<K>,
) -> Result<Option<RealLogarithms<K>>> {
    let Some(conjugation) = Conjugation::new(&integral.constants)? else {
        return Ok(None);
    };
    let reals = conjugation.fixed.clone();
    let radicand = conjugation.radicand()?;
    let algebra = cleared(k, &reals, &Algebra::new(k, &integrand.extensions)?)?;
    let half = k.inverse(&k.integer(2)?)?;
    let mut logarithms = Vec::new();
    let mut arctangents = Vec::new();
    for term in &integral.logarithms {
        let (alpha, gamma) = conjugation.parts(&term.coefficient)?;
        let mut real = Vec::with_capacity(term.argument.len());
        let mut imaginary = Vec::with_capacity(term.argument.len());
        for c in &term.argument {
            let (a, b) = fraction_parts(&integral.constants, &conjugation, c)?;
            real.push(a);
            imaginary.push(b);
        }
        if !alpha.is_zero() {
            let norm = sum_of_squares(&reals, &algebra, &real, &imaginary, &radicand)?;
            logarithms.push((polynomial::scale(k, &alpha, &half)?, norm));
        }
        // A constant argument of u contributes a constant.
        let vanishes =
            |values: &[Fraction<Polynomial<K::Element>>]| values.iter().all(Fraction::is_zero);
        if !gamma.is_zero() && !vanishes(&real) && !vanishes(&imaginary) {
            arctangents.push(Arctangent {
                coefficient: reals.negate(&gamma)?,
                numerator: imaginary,
                denominator: real,
            });
        }
    }
    Ok(Some(RealLogarithms {
        reals,
        radicand,
        logarithms,
        arctangents,
    }))
}

/// `a² + d b²`.
fn sum_of_squares<K: Field>(
    k: &K,
    algebra: &Cleared<K::Element>,
    a: &[Fraction<K::Element>],
    b: &[Fraction<K::Element>],
    d: &K::Element,
) -> Result<MonomialCoordinates<K::Element>> {
    let both: Vec<Fraction<K::Element>> = a.iter().chain(b).cloned().collect();
    let (both, below) = over_common_denominator(k, &both)?;
    let (a, b) = both.split_at(a.len());
    let below = polynomial::multiply(k, &below, &below)?;
    let below = polynomial::multiply(k, &below, algebra.product_denominator())?;
    let (a, b) = (algebra.multiply(k, a, a)?, algebra.multiply(k, b, b)?);
    let mut result = Vec::with_capacity(a.len());
    for (x, y) in a.iter().zip(&b) {
        let sum = polynomial::add(k, x, &polynomial::scale(k, y, d)?)?;
        result.push(Fraction::new(k, sum, below.clone())?);
    }
    Ok(result)
}

/// `(A, B)` with `c = A + δ B`, through the conjugate of the denominator.
fn fraction_parts<K: BaseField>(
    constants: &AlgebraicExtension<K>,
    conjugation: &Conjugation<'_, K>,
    c: &Fraction<Polynomial<K::Element>>,
) -> Result<Pair<Fraction<Polynomial<K::Element>>>> {
    let mut conjugate = Vec::with_capacity(c.denominator().coefficients().len());
    for value in c.denominator().coefficients() {
        conjugate.push(conjugation.conjugate(value)?);
    }
    let conjugate = Polynomial::new(constants, conjugate);
    let above = polynomial::multiply(constants, c.numerator(), &conjugate)?;
    let below = polynomial::multiply(constants, c.denominator(), &conjugate)?;
    let (real, imaginary) = polynomial_parts(conjugation, &above)?;
    // The product with its conjugate has no imaginary part.
    let (below, _) = polynomial_parts(conjugation, &below)?;
    let reals = &conjugation.fixed;
    Ok((
        Fraction::new(reals, real, below.clone())?,
        Fraction::new(reals, imaginary, below)?,
    ))
}

fn polynomial_parts<K: BaseField>(
    conjugation: &Conjugation<'_, K>,
    p: &Polynomial<Polynomial<K::Element>>,
) -> Result<Pair<Polynomial<Polynomial<K::Element>>>> {
    let mut real = Vec::with_capacity(p.coefficients().len());
    let mut imaginary = Vec::with_capacity(p.coefficients().len());
    for c in p.coefficients() {
        let (a, b) = conjugation.parts(c)?;
        real.push(a);
        imaginary.push(b);
    }
    let reals = &conjugation.fixed;
    Ok((
        Polynomial::new(reals, real),
        Polynomial::new(reals, imaginary),
    ))
}
