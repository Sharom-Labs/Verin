//! The rational solutions of `L y = Σ cⱼ gⱼ` with constants `cⱼ`: a
//! denominator from the exponents at the singular points, then the
//! polynomial solutions of the operator for the numerator.
//!
//! S. A. Abramov, K. Yu. Kvashenko, Fast algorithms to search for the
//! rational solutions of linear differential equations with polynomial
//! coefficients, ISSAC 1991, 267-270.

use verin_kernel::Error;

use super::local::falling_factorial;
use super::polynomial_solutions::DEGREE;
use super::{Operator, clear_denominators, multiply, polynomial_solutions};
use crate::field::{ConstantField, ExtensionField, Field, Fraction, FunctionField, integer_roots};
use crate::polynomial::{self, Polynomial};

/// Every pair `(y, c)` with `L y = Σ cⱼ gⱼ` and `y` rational.
#[derive(Clone, Debug)]
pub struct RationalSolutions<E> {
    /// A basis of the pairs, as a vector space over the constants.
    pub basis: Vec<(Fraction<E>, Vec<E>)>,
    /// See [`super::PolynomialSolutions`].
    pub truncated: bool,
}

/// The order that `L y` has for a `y` of order `n` at the roots of
/// `factor`, less `n`, and the integers `n` where it is higher.
fn exponents_at<K: ConstantField>(
    k: &K,
    coefficients: &[Polynomial<K::Element>],
    factor: &Polynomial<K::Element>,
) -> Result<(i64, Vec<i64>), Error> {
    let extension = ExtensionField::new(k, factor)?;
    let at = extension.generator()?;
    let lift =
        |p: &Polynomial<K::Element>| polynomial::map(k, &extension, p, |c| Ok(extension.embed(c)));
    let slope = polynomial::evaluate(&extension, &lift(&polynomial::derivative(k, factor)?)?, &at)?;
    let mut terms = Vec::new();
    for (order, a) in coefficients.iter().enumerate() {
        if a.is_zero() {
            continue;
        }
        let (valuation, cofactor) = polynomial::valuation(k, a, factor)?;
        // a = (x - t)^v factor'(t)^v cofactor(t) + ...
        let mut lead = polynomial::evaluate(&extension, &lift(&cofactor)?, &at)?;
        for _ in 0..valuation {
            lead = extension.multiply(&lead, &slope)?;
        }
        terms.push((order, valuation as i64 - order as i64, lead));
    }
    let shift = terms
        .iter()
        .map(|(_, shift, _)| *shift)
        .min()
        .ok_or_else(|| crate::internal("the zero operator has no exponents"))?;
    let mut indicial = Polynomial::zero();
    for (order, _, lead) in terms.iter().filter(|(_, own, _)| *own == shift) {
        let term = polynomial::scale(&extension, &falling_factorial(&extension, *order)?, lead)?;
        indicial = polynomial::add(&extension, &indicial, &term)?;
    }
    // An integer is a root in K(t) where it is one of the coefficient of
    // every power of t.
    let mut common = Polynomial::zero();
    for power in 0..factor.degree_or_zero() {
        let part = indicial
            .coefficients()
            .iter()
            .map(|c| c.coefficient(k, power))
            .collect();
        common = polynomial::gcd(k, &common, &Polynomial::new(k, part))?;
    }
    Ok((shift, integer_roots(k, &common)?))
}

pub fn rational_solutions<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
    right: &[Fraction<K::Element>],
) -> Result<RationalSolutions<K::Element>, Error> {
    let k = f.constants;
    let (coefficients, multiplier) = clear_denominators(f, operator)?;
    let Some(lead) = coefficients.last() else {
        return Err(crate::internal(
            "the zero operator has no rational solutions",
        ));
    };
    let scaled = right
        .iter()
        .map(|g| f.multiply(&multiplier, g))
        .collect::<Result<Vec<_>, _>>()?;
    let mut places = lead.clone();
    for g in &scaled {
        places = polynomial::least_common_multiple(k, &places, &g.denominator)?;
    }
    let mut outside = f.one();
    let mut truncated = false;
    for (factor, _) in k.factor(&places)? {
        let (shift, exponents) = exponents_at(k, &coefficients, &factor)?;
        let mut lowest = exponents.first().copied();
        for g in scaled.iter().filter(|g| !f.is_zero(g)) {
            let above = polynomial::valuation(k, &g.numerator, &factor)?.0 as i64;
            let below = polynomial::valuation(k, &g.denominator, &factor)?.0 as i64;
            let reached = above - below - shift;
            lowest = Some(lowest.map_or(reached, |lowest| lowest.min(reached)));
        }
        // Without a possible order only y = 0 is left, and any ansatz has it.
        let lowest = lowest.unwrap_or(0);
        if lowest.saturating_abs() > DEGREE {
            // The power would be written out. Without it only solutions of
            // a lower order there are found.
            truncated = true;
            continue;
        }
        if lowest != 0 {
            let power = f.power(&f.polynomial(&factor), lowest)?;
            outside = f.multiply(&outside, &power)?;
        }
    }
    let inner = multiply(f, operator, &Operator::scalar(f, outside.clone()))?;
    let found = polynomial_solutions(f, &inner, right, None)?;
    let mut basis = Vec::with_capacity(found.basis.len());
    for (numerator, constants) in found.basis {
        basis.push((f.multiply(&outside, &f.polynomial(&numerator))?, constants));
    }
    Ok(RationalSolutions {
        basis,
        truncated: truncated || found.truncated,
    })
}
