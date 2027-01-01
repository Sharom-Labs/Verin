//! From an integrand, a combination of monomials in algebraic functions, to
//! a differential on a curve in a coordinate for which `x = ∞` is
//! unramified and has no pole of it. Then every pole is at a finite place,
//! and ideals are all the divisors that occur.

mod coordinate;
mod general;
mod root;

use verin_arithmetic::Rational;

use crate::algebra::{Extension, MonomialCoordinates};
use crate::derivation::BasisDerivatives;
use crate::error::{Error, Result};
use crate::field::{Field, NumberField, RationalField};
use crate::fraction::Fraction;
use crate::function_field::{Element, FunctionField};
use crate::outcome::{IncompleteReason, Limits};
use crate::polynomial::Polynomial;

/// The differential `Σ coefficients[i] eᵢ dx`, where the `eᵢ` are the
/// monomials of the algebra that `extensions` define; see
/// [`Algebra`](crate::Algebra).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlgebraicIntegrand {
    pub extensions: Vec<Extension<Rational>>,
    /// One for each monomial.
    pub coefficients: MonomialCoordinates<Rational>,
}

impl AlgebraicIntegrand {
    /// `Σ coefficients[j] yʲ dx` with `y^degree = radicand`; missing
    /// coefficients are zero.
    pub fn with_root(
        k: &RationalField<'_>,
        degree: usize,
        radicand: Fraction<Rational>,
        mut coefficients: Vec<Fraction<Rational>>,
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
    fn dimension(&self) -> Result<usize> {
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

    /// Degree and radicand, if there is one function and it is a root.
    fn as_root(&self) -> Option<(usize, &Fraction<Rational>)> {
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
pub struct Model<'r> {
    pub field: FunctionField<RationalField<'r>>,
    pub derivatives: BasisDerivatives<Rational>,
    /// The differential divided by `dt` or `dx`.
    pub integrand: Element<Rational>,
    pub center: Option<Rational>,
    basis: BasisInMonomials,
}

/// The basis in the input's monomials, with coefficients in `x`.
struct BasisInMonomials {
    /// `bⱼ` is the sum of `coefficient · monomial` over `entries[j]`.
    entries: Vec<Vec<(usize, Fraction<Rational>)>>,
    /// The number of monomials.
    dimension: usize,
}

pub enum Preparation<'r> {
    /// No algebraic function occurs.
    Rational,
    Ready(Box<Model<'r>>),
    Incomplete(IncompleteReason),
}

impl<'r> Model<'r> {
    /// The model of all terms of `integrand` but the one of the monomial 1.
    pub fn new(
        k: RationalField<'r>,
        integrand: &AlgebraicIntegrand,
        limits: &Limits,
    ) -> Result<Preparation<'r>> {
        let dimension = integrand.dimension()?;
        if integrand.coefficients.iter().skip(1).all(Fraction::is_zero) {
            return Ok(Preparation::Rational);
        }
        if dimension > limits.field_degree {
            return Ok(Preparation::Incomplete(IncompleteReason::FieldDegree {
                needed: dimension,
                limit: limits.field_degree,
            }));
        }
        match integrand.as_root() {
            Some((degree, radicand)) => root::prepare(k, degree, radicand, &integrand.coefficients),
            None => general::prepare(k, integrand),
        }
    }

    /// The coordinates of an element in the monomials, over an extension of
    /// the constants, in `x`.
    pub fn in_monomials(
        &self,
        constants: &NumberField<'r>,
        element: &Element<Polynomial<Rational>>,
    ) -> Result<MonomialCoordinates<Polynomial<Rational>>> {
        let center = self.center.as_ref().map(|a| constants.embed(a));
        self.basis.expand(constants, element, center.as_ref(), |c| {
            constants.embed_fraction(c)
        })
    }

    /// The same over ℚ.
    pub fn rational_in_monomials(
        &self,
        element: &Element<Rational>,
    ) -> Result<MonomialCoordinates<Rational>> {
        let k = self.field.constants();
        self.basis
            .expand(k, element, self.center.as_ref(), |c| Ok(c.clone()))
    }
}

impl BasisInMonomials {
    fn expand<K: Field>(
        &self,
        k: &K,
        element: &Element<K::Element>,
        center: Option<&K::Element>,
        embed: impl Fn(&Fraction<Rational>) -> Result<Fraction<K::Element>>,
    ) -> Result<MonomialCoordinates<K::Element>> {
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
