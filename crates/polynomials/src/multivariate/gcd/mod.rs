//! Greatest common divisors over the integers with cofactors.
//!
//! Integer contents are split off; the variables either polynomial uses
//! are reordered by decreasing degree. One variable goes to the dense
//! modular algorithm. Several try the heuristic gcd first (a few big
//! integer evaluations, fast on sparse inputs and moderate degrees), then
//! Brown's dense modular algorithm, which always finishes. Both return
//! only cofactors that multiply back exactly.

mod brown;
mod heuristic;
pub(crate) mod modular;

#[allow(unused_imports)]
pub(crate) use brown::{FIRST_PRIME_CANDIDATE, combine, previous_prime};

use cedar_arithmetic::Integer;
use cedar_execution::Run;

use super::variables::{
    degrees, divide_coefficients, is_constant, restore_variables, scale, select_variables,
};
use super::{Monomial, MonomialOrder, MultivariateIntegerPolynomial};
use crate::{IntegerPolynomial, PolynomialError};

type Triple = (
    MultivariateIntegerPolynomial,
    MultivariateIntegerPolynomial,
    MultivariateIntegerPolynomial,
);

impl MultivariateIntegerPolynomial {
    /// `(g, self / g, other / g)` with `g` the greatest common divisor,
    /// its leading term (in the polynomials' order) positive. When both
    /// are zero, `g` and both cofactors are zero (`0 = 0 * 0`).
    pub fn gcd(
        &self,
        other: &MultivariateIntegerPolynomial,
        run: &Run,
    ) -> Result<Triple, PolynomialError> {
        if self.variable_count() != other.variable_count() || self.order() != other.order() {
            return Err(PolynomialError::DifferentRings);
        }
        run.check()?;
        let count = self.variable_count();
        let order = self.order();
        if self.is_zero() || other.is_zero() {
            return Ok(with_zero(self, other));
        }
        let left_content = self.content(run)?;
        let right_content = other.content(run)?;
        let content = left_content.gcd(&right_content, run)?;
        let left =
            divide_coefficients(self, &left_content, run)?.with_order(MonomialOrder::Lexicographic);
        let right = divide_coefficients(other, &right_content, run)?
            .with_order(MonomialOrder::Lexicographic);
        let chosen = choose_variables(&left, &right);
        let (gcd, left, right) = if is_constant(&left) || is_constant(&right) {
            let one = MultivariateIntegerPolynomial::constant(count, order, Integer::ONE);
            (one, left.with_order(order), right.with_order(order))
        } else if chosen.len() == 1 {
            let index = chosen[0];
            let (gcd, left, right) = dense(&left, index).gcd(&dense(&right, index), run)?;
            (
                sparse(&gcd, count, index, order)?,
                sparse(&left, count, index, order)?,
                sparse(&right, count, index, order)?,
            )
        } else {
            let left_selected = select_variables(&left, &chosen)?;
            let right_selected = select_variables(&right, &chosen)?;
            let (gcd, left, right) = primitive_gcd(&left_selected, &right_selected, run)?;
            (
                restore_variables(&gcd, &chosen, count, order)?,
                restore_variables(&left, &chosen, count, order)?,
                restore_variables(&right, &chosen, count, order)?,
            )
        };
        let left_scale = left_content.divide_floor(&content, run)?.0;
        let right_scale = right_content.divide_floor(&content, run)?.0;
        let negative = gcd.leading_term().is_some_and(|term| term.1.is_negative());
        let sign = if negative {
            Integer::from_i64(-1)
        } else {
            Integer::ONE
        };
        Ok((
            scale(&gcd, &content.multiply(&sign, run)?, run)?,
            scale(&left, &left_scale.multiply(&sign, run)?, run)?,
            scale(&right, &right_scale.multiply(&sign, run)?, run)?,
        ))
    }
}

/// `gcd(0, b) = ±b` with cofactors `0` and `±1`.
fn with_zero(
    left: &MultivariateIntegerPolynomial,
    right: &MultivariateIntegerPolynomial,
) -> Triple {
    let count = left.variable_count();
    let order = left.order();
    let zero = MultivariateIntegerPolynomial::zero(count, order);
    if left.is_zero() && right.is_zero() {
        return (zero.clone(), zero.clone(), zero);
    }
    let nonzero = if left.is_zero() { right } else { left };
    let negative = nonzero
        .leading_term()
        .is_some_and(|term| term.1.is_negative());
    let (gcd, unit) = if negative {
        (
            nonzero.negate(),
            MultivariateIntegerPolynomial::constant(count, order, Integer::from_i64(-1)),
        )
    } else {
        (
            nonzero.clone(),
            MultivariateIntegerPolynomial::constant(count, order, Integer::ONE),
        )
    };
    if left.is_zero() {
        (gcd, zero, unit)
    } else {
        (gcd, unit, zero)
    }
}

/// The variables either polynomial uses, by decreasing degree (ties by
/// index): the first is Brown's main variable.
fn choose_variables(
    left: &MultivariateIntegerPolynomial,
    right: &MultivariateIntegerPolynomial,
) -> Vec<usize> {
    let left_degrees = degrees(left);
    let right_degrees = degrees(right);
    let mut used = Vec::new();
    let mut index = 0;
    while index < left_degrees.len() {
        let degree = left_degrees[index].max(right_degrees[index]);
        if degree > 0 {
            used.push((degree, index));
        }
        index += 1;
    }
    used.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    used.into_iter().map(|(_, index)| index).collect()
}

/// The gcd of primitive nonconstant polynomials using all their
/// variables, lexicographic; sign not normalized.
fn primitive_gcd(
    left: &MultivariateIntegerPolynomial,
    right: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Triple, PolynomialError> {
    let count = left.variable_count();
    if let Some(result) = heuristic::heuristic_gcd(left, right, count, run)? {
        return Ok(result);
    }
    brown::brown_gcd(left, right, run)
}

/// `polynomial`, in `x_index` only, as a dense polynomial.
fn dense(polynomial: &MultivariateIntegerPolynomial, index: usize) -> IntegerPolynomial {
    let degree = degrees(polynomial)[index] as usize;
    let mut coefficients = vec![Integer::ZERO; degree + 1];
    for (monomial, coefficient) in polynomial.terms() {
        coefficients[monomial.exponents()[index] as usize] = coefficient.clone();
    }
    IntegerPolynomial::new(coefficients)
}

fn sparse(
    polynomial: &IntegerPolynomial,
    count: usize,
    index: usize,
    order: MonomialOrder,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    let mut terms = Vec::with_capacity(polynomial.coefficients().len());
    let mut power = polynomial.coefficients().len();
    while power > 0 {
        power -= 1;
        let coefficient = &polynomial.coefficients()[power];
        if !coefficient.is_zero() {
            let mut exponents = vec![0; count];
            exponents[index] = power as u32;
            terms.push((Monomial::new(exponents), coefficient.clone()));
        }
    }
    MultivariateIntegerPolynomial::new(count, order, terms)
}
