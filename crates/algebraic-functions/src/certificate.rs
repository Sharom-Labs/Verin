//! The check of an integral by its derivative, in the input's own algebra
//! over `K(s)(x)` and its basis of monomials.
//!
//! It uses nothing of the algorithm: no integral basis, no change of
//! coordinate, no divisor. What it needs is rational function arithmetic,
//! the equations of the algebraic functions, and the derivatives that
//! follow from them.

use crate::algebra::{Algebra, over_common_denominator};
use crate::cleared::Cleared;
use crate::error::Result;
use crate::field::Field;
use crate::fraction::Fraction;
use crate::model::AlgebraicIntegrand;
use crate::outcome::ElementaryIntegral;
use crate::polynomial::{self, Polynomial};

/// Whether the derivative of `integral` is `integrand`.
///
/// The identity is checked without inverses: with the algebraic part `v`,
/// the rational part `r`, and the logarithms `cᵢ log uᵢ`, it is
///
/// `Σᵢ cᵢ uᵢ′ Π_(k≠i) u_k = (integrand − r − v′) Π u_k`,
///
/// and no `uᵢ` is zero. Dividing by `Π u_k` needs that the algebra is a
/// field, or that the `uᵢ` have no zeros on the component in question.
pub fn verify<K: Field>(
    k: &K,
    integrand: &AlgebraicIntegrand<K::Element>,
    integral: &ElementaryIntegral<K>,
) -> Result<bool> {
    let constants = &integral.constants;
    let embed = |c: &Fraction<K::Element>| constants.embed_fraction(c);
    let algebra = Algebra::new(k, &integrand.extensions)?;
    if integrand.coefficients.len() != algebra.dimension()
        || integral.algebraic.len() != algebra.dimension()
    {
        return Ok(false);
    }
    // integrand − r − v′, over the base.
    let derivative = algebra.derivative(k, &integral.algebraic)?;
    let mut left_over = Vec::with_capacity(algebra.dimension());
    for (index, (c, of_algebraic)) in integrand.coefficients.iter().zip(&derivative).enumerate() {
        let mut rest = c.add(&of_algebraic.negate(k)?, k)?;
        if index == 0 {
            rest = rest.add(&integral.rational.negate(k)?, k)?;
        }
        left_over.push(embed(&rest)?);
    }
    if integral.logarithms.is_empty() {
        return Ok(left_over.iter().all(Fraction::is_zero));
    }
    let algebra = Cleared::new(k, &algebra)?.embedded(constants);
    // `sum / (derivative_denominator · product)` is the sum of the terms so
    // far, where a power of the products' denominator has been left out of
    // both.
    let mut product = vec![Polynomial::zero(); algebra.dimension()];
    product[0] = Polynomial::one(constants);
    let mut sum = vec![Polynomial::zero(); algebra.dimension()];
    for term in &integral.logarithms {
        if term.argument.len() != algebra.dimension() {
            return Ok(false);
        }
        // log (U/d) = log U − log d, and d is a function of x alone.
        let (u, below) = over_common_denominator(constants, &term.argument)?;
        if u.iter().all(Polynomial::is_zero) {
            return Ok(false);
        }
        if !below.is_constant() {
            let slope = polynomial::derivative(constants, &below)?;
            let slope = polynomial::scale(constants, &slope, &term.coefficient)?;
            left_over[0] = left_over[0].add(&Fraction::new(constants, slope, below)?, constants)?;
        }
        let mut own = algebra.multiply(constants, &algebra.derivative(constants, &u)?, &product)?;
        for entry in &mut own {
            *entry = polynomial::scale(constants, entry, &term.coefficient)?;
        }
        sum = algebra.multiply(constants, &sum, &u)?;
        for (slot, entry) in sum.iter_mut().zip(&own) {
            *slot = polynomial::add(constants, slot, entry)?;
        }
        product = algebra.multiply(constants, &product, &u)?;
    }
    let (rest, below) = over_common_denominator(constants, &left_over)?;
    let right = algebra.multiply(constants, &rest, &product)?;
    let of_sum = polynomial::multiply(constants, &below, algebra.product_denominator())?;
    for (x, y) in sum.iter().zip(&right) {
        let x = polynomial::multiply(constants, x, &of_sum)?;
        if x != polynomial::multiply(constants, y, algebra.derivative_denominator())? {
            return Ok(false);
        }
    }
    Ok(true)
}
