//! The check of an integral by its derivative, in the input's own algebra
//! over `ℚ(s)(x)` and its basis of monomials.
//!
//! It uses nothing of the algorithm: no integral basis, no change of
//! coordinate, no divisor. What it needs is rational function arithmetic,
//! the equations of the algebraic functions, and the derivatives that
//! follow from them.

use verin_arithmetic::Rational;

use crate::algebra::Algebra;
use crate::error::Result;
use crate::field::{NumberField, RationalField};
use crate::fraction::Fraction;
use crate::model::AlgebraicIntegrand;
use crate::outcome::ElementaryIntegral;

/// Whether the derivative of `integral` is `integrand`.
///
/// The identity is checked without inverses: with the algebraic part `v`,
/// the rational part `r`, and the logarithms `cᵢ log uᵢ`, it is
///
/// `Σᵢ cᵢ uᵢ′ Π_(k≠i) u_k = (integrand − r − v′) Π u_k`,
///
/// and no `uᵢ` is zero. Dividing by `Π u_k` needs that the algebra is a
/// field, or that the `uᵢ` have no zeros on the component in question.
pub fn verify(
    rationals: RationalField<'_>,
    integrand: &AlgebraicIntegrand,
    integral: &ElementaryIntegral<'_>,
) -> Result<bool> {
    let constants = &integral.constants;
    let embed = |c: &Fraction<Rational>| constants.embed_fraction(c);
    let algebra = Algebra::new(&rationals, &integrand.extensions)?;
    if integrand.coefficients.len() != algebra.dimension()
        || integral.algebraic.len() != algebra.dimension()
    {
        return Ok(false);
    }
    // integrand − r − v′, over ℚ.
    let derivative = algebra.derivative(&rationals, &integral.algebraic)?;
    let mut left_over = Vec::with_capacity(algebra.dimension());
    for (index, (c, of_algebraic)) in integrand.coefficients.iter().zip(&derivative).enumerate() {
        let mut rest = c.add(&of_algebraic.negate(&rationals)?, &rationals)?;
        if index == 0 {
            rest = rest.add(&integral.rational.negate(&rationals)?, &rationals)?;
        }
        left_over.push(embed(&rest)?);
    }
    if integral.logarithms.is_empty() {
        return Ok(left_over.iter().all(Fraction::is_zero));
    }
    let algebra = algebra.with_constants::<NumberField<'_>>(&embed)?;
    // `sum / product` is the sum of the terms so far.
    let mut product = algebra.monomial(constants, 0);
    let mut sum = algebra.zero(constants);
    for term in &integral.logarithms {
        let u = &term.argument;
        if u.len() != algebra.dimension() || u.iter().all(Fraction::is_zero) {
            return Ok(false);
        }
        let mut own = algebra.multiply(constants, &algebra.derivative(constants, u)?, &product)?;
        for entry in &mut own {
            *entry = entry.scale(&term.coefficient, constants)?;
        }
        sum = algebra.multiply(constants, &sum, u)?;
        for (slot, entry) in sum.iter_mut().zip(&own) {
            *slot = slot.add(entry, constants)?;
        }
        product = algebra.multiply(constants, &product, u)?;
    }
    Ok(sum == algebra.multiply(constants, &left_over, &product)?)
}
