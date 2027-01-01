//! From an integrand, a combination of monomials in algebraic functions, to
//! a differential on a curve in a coordinate for which `x = ∞` is
//! unramified and has no pole of it. Then every pole is at a finite place,
//! and ideals are all the divisors that occur.

mod coordinate;
mod general;
mod root;

use verin_arithmetic::Rational;

use crate::algebra::{Algebra, Extension, MonomialCoordinates};
use crate::derivation::BasisDerivatives;
use crate::error::{Error, Result};
use crate::field::{AlgebraicExtension, Field};
use crate::fraction::Fraction;
use crate::function_field::{Element, FunctionField};
use crate::outcome::IncompleteReason;
use crate::polynomial::Polynomial;

/// The differential `Σ coefficients[i] eᵢ dx`, where the `eᵢ` are the
/// monomials of the algebra that `extensions` define; see
/// [`Algebra`](crate::Algebra).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlgebraicIntegrand<E = Rational> {
    pub extensions: Vec<Extension<E>>,
    /// One for each monomial.
    pub coefficients: MonomialCoordinates<E>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> AlgebraicIntegrand<E> {
    /// `Σ coefficients[j] yʲ dx` with `y^degree = radicand`; missing
    /// coefficients are zero.
    pub fn with_root<K: Field<Element = E>>(
        k: &K,
        degree: usize,
        radicand: Fraction<E>,
        mut coefficients: Vec<Fraction<E>>,
    ) -> Result<Self> {
        if coefficients.len() > degree {
            return Err(Error::InvalidInput(
                "an integrand has too many coefficients",
            ));
        }
        coefficients.resize(degree, Fraction::zero(k));
        Ok(AlgebraicIntegrand {
            extensions: vec![Extension::root(k, degree, vec![radicand])],
            coefficients,
        })
    }

    /// The number of monomials, and a check of the shape.
    pub(crate) fn dimension(&self) -> Result<usize> {
        let mut dimension: usize = 1;
        for extension in &self.extensions {
            dimension = dimension.saturating_mul(extension.degree);
            if extension.degree == 0 || extension.power.len() != dimension {
                return Err(Error::InvalidInput("an algebraic equation is malformed"));
            }
        }
        if self.coefficients.len() != dimension {
            return Err(Error::InvalidInput(
                "an integrand has the wrong number of coefficients",
            ));
        }
        Ok(dimension)
    }

    /// The integrand as a rational function, its trace over K(x) divided by
    /// the degree, and a rest of trace zero.
    ///
    /// The integral of the first is always elementary, so this changes
    /// nothing about the second; and the rest has the fewest residues: those
    /// over one point add up to zero.
    pub(crate) fn without_trace<K: Field<Element = E>>(
        &self,
        k: &K,
    ) -> Result<(Fraction<E>, AlgebraicIntegrand<E>)> {
        let trace = if self.as_root().is_some() {
            self.coefficients[0].clone()
        } else {
            let degree = i64::try_from(self.coefficients.len())
                .map_err(|_| Error::Internal("a degree overflowed"))?;
            Algebra::new(k, &self.extensions)?
                .trace(k, &self.coefficients)?
                .scale(&k.inverse(&k.integer(degree)?)?, k)?
        };
        let mut rest = self.clone();
        rest.coefficients[0] = rest.coefficients[0].add(&trace.negate(k)?, k)?;
        Ok((trace, rest))
    }

    /// Degree and radicand, if there is one function and it is a root.
    pub(crate) fn as_root(&self) -> Option<(usize, &Fraction<E>)> {
        let [extension] = self.extensions.as_slice() else {
            return None;
        };
        let (radicand, others) = extension.power.split_first()?;
        (!radicand.is_zero() && others.iter().all(Fraction::is_zero))
            .then_some((extension.degree, radicand))
    }
}

/// The differential on its curve. With a `center` `a` the curve's
/// coordinate is `t = 1/(x − a)`; without one it is `x`.
pub(crate) struct Model<K: Field> {
    pub(crate) field: FunctionField<K>,
    pub(crate) derivatives: BasisDerivatives<K::Element>,
    /// The differential divided by `dt` or `dx`.
    pub(crate) integrand: Element<K::Element>,
    pub(crate) center: Option<K::Element>,
    basis: BasisInMonomials<K::Element>,
}

/// The basis in the input's monomials, with coefficients in `x`.
struct BasisInMonomials<E> {
    /// `bⱼ` is the sum of `coefficient · monomial` over `entries[j]`.
    entries: Vec<Vec<(usize, Fraction<E>)>>,
    /// The number of monomials.
    dimension: usize,
}

pub(crate) enum Preparation<K: Field> {
    /// The integrand is zero.
    Zero,
    Ready(Box<Model<K>>),
    Incomplete(IncompleteReason),
}

impl<K: Field> Model<K> {
    /// The model of an integrand of trace zero.
    pub(crate) fn prepare(
        k: &K,
        integrand: &AlgebraicIntegrand<K::Element>,
    ) -> Result<Preparation<K>> {
        integrand.dimension()?;
        if integrand.coefficients.iter().all(Fraction::is_zero) {
            return Ok(Preparation::Zero);
        }
        match integrand.as_root() {
            Some((degree, radicand)) => root::prepare(k, degree, radicand, &integrand.coefficients),
            None => general::prepare(k, integrand),
        }
    }

    /// The coordinates of an element in the monomials, over an extension of
    /// the constants, in `x`.
    pub(crate) fn in_monomials(
        &self,
        constants: &AlgebraicExtension<K>,
        element: &Element<Polynomial<K::Element>>,
    ) -> Result<MonomialCoordinates<Polynomial<K::Element>>> {
        let center = self.center.as_ref().map(|a| constants.embed(a));
        self.basis.expand(constants, element, center.as_ref(), |c| {
            constants.embed_fraction(c)
        })
    }

    /// The same over the base.
    pub(crate) fn rational_in_monomials(
        &self,
        element: &Element<K::Element>,
    ) -> Result<MonomialCoordinates<K::Element>> {
        let k = self.field.constants();
        self.basis
            .expand(k, element, self.center.as_ref(), |c| Ok(c.clone()))
    }
}

impl<E: Clone + PartialEq + std::fmt::Debug> BasisInMonomials<E> {
    fn expand<L: Field>(
        &self,
        k: &L,
        element: &Element<L::Element>,
        center: Option<&L::Element>,
        embed: impl Fn(&Fraction<E>) -> Result<Fraction<L::Element>>,
    ) -> Result<MonomialCoordinates<L::Element>> {
        let below = coordinate::in_original(k, element.denominator(), center)?.inverse(k)?;
        let mut result = vec![Fraction::zero(k); self.dimension];
        for (entry, basis) in element.numerators().iter().zip(&self.entries) {
            if entry.is_zero() {
                continue;
            }
            let factor = coordinate::in_original(k, entry, center)?.multiply(&below, k)?;
            for (monomial, coefficient) in basis {
                let term = factor.multiply(&embed(coefficient)?, k)?;
                result[*monomial] = result[*monomial].add(&term, k)?;
            }
        }
        Ok(result)
    }
}
