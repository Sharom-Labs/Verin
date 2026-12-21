//! Trial division by `x + h`, keeping the coefficients in the other
//! variables as sparse polynomials. For low degree in `x`, Horner's
//! recurrence replaces term-by-term division by a few packed products.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::{Monomial, MultivariateIntegerPolynomial as Poly};
use crate::PolynomialError;

pub(super) const MIN_TERMS: usize = 128;
const MAX_DEGREE: usize = 2;

/// Find a variable with the pure monic `x^degree` as its only term at
/// that degree or above, in either part of the coefficient ring.
pub(super) fn variable(real: &Poly, imaginary: Option<&Poly>, degree: u32) -> Option<usize> {
    let mut occurrences = vec![0_u8; real.variable_count()];
    for (monomial, coefficient) in real.terms() {
        let unit_lead =
            *coefficient == Integer::ONE && monomial.total_degree() == u64::from(degree);
        for (i, &e) in monomial.exponents().iter().enumerate() {
            if e >= degree {
                occurrences[i] = if occurrences[i] == 0 && e == degree && unit_lead {
                    1
                } else {
                    2
                };
            }
        }
    }
    if let Some(imaginary) = imaginary {
        for (monomial, _) in imaginary.terms() {
            for (i, &e) in monomial.exponents().iter().enumerate() {
                if e >= degree {
                    occurrences[i] = 2;
                }
            }
        }
    }
    occurrences.iter().position(|&n| n == 1)
}

pub(super) fn coefficients(p: &Poly, x: usize) -> Option<[Poly; MAX_DEGREE + 1]> {
    let mut rows: [Vec<_>; MAX_DEGREE + 1] = Default::default();
    for (m, c) in p.terms() {
        let row = rows.get_mut(m.exponents()[x] as usize)?;
        row.push((m.with_exponent(x, 0), c.clone()));
    }
    // Stripping one fixed power preserves the order within its row.
    Some(rows.map(|terms| Poly::from_sorted_terms(p.variable_count(), p.order(), terms)))
}

pub(super) fn tail(p: &Poly, x: usize) -> Poly {
    let terms = p
        .terms()
        .iter()
        .filter(|(m, _)| m.exponents()[x] == 0)
        .cloned()
        .collect();
    Poly::from_sorted_terms(p.variable_count(), p.order(), terms)
}

pub(super) fn assemble(
    template: &Poly,
    x: usize,
    rows: Vec<Poly>,
) -> Result<Poly, PolynomialError> {
    let terms: Vec<(Monomial, Integer)> = rows
        .iter()
        .rev()
        .enumerate()
        .flat_map(|(i, row)| {
            row.terms()
                .iter()
                .map(move |(m, c)| (m.with_exponent(x, i as u32), c.clone()))
        })
        .collect();
    Poly::new(template.variable_count(), template.order(), terms)
}

pub(super) fn quotient(a: &Poly, b: &Poly, run: &Run) -> Result<Option<Poly>, PolynomialError> {
    if a.terms().len() < MIN_TERMS {
        return Ok(None);
    }
    let negative = b.leading_term().is_some_and(|(_, c)| c.is_negative());
    let unit = negative.then(|| b.negate());
    let b = unit.as_ref().unwrap_or(b);
    let Some(x) = variable(b, None, 1) else {
        return Ok(None);
    };
    let Some(result) = quotient_in(a, b, x, run)? else {
        return Ok(None);
    };
    Ok(Some(if negative { result.negate() } else { result }))
}

pub(super) fn quotient_in(
    a: &Poly,
    b: &Poly,
    x: usize,
    run: &Run,
) -> Result<Option<Poly>, PolynomialError> {
    let Some(rows) = coefficients(a, x) else {
        return Ok(None);
    };
    let h = tail(b, x);
    let mut carry = Poly::zero(a.variable_count(), a.order());
    let mut result = Vec::new();
    for row in rows.into_iter().rev() {
        carry = row.subtract(&h.multiply(&carry, run)?)?;
        result.push(carry.clone());
    }
    if !result.pop().is_some_and(|r| r.is_zero()) {
        return Ok(None);
    }
    Ok(Some(assemble(a, x, result)?))
}
