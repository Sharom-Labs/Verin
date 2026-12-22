//! A cheap integer translation can make the restricted problem sparse.

use verin_arithmetic::Integer;
use verin_execution::Run;

use crate::{IntegerPolynomial, PolynomialError};

pub(super) struct Centered {
    pub(super) polynomial: IntegerPolynomial,
    pub(super) offset: Integer,
    pub(super) point: Vec<Integer>,
}

/// Try to eliminate the coefficient just below the leading term. Keep
/// the shift only if it substantially reduces coefficient size and is
/// realized by an integer specialization of the other variables. That
/// specialization supplies the evidence for irreducibility after lifting.
pub(super) fn center(
    polynomial: &IntegerPolynomial,
    weights: &[Integer],
    run: &Run,
) -> Result<Option<Centered>, PolynomialError> {
    let Some(degree) = polynomial.degree().filter(|&d| d >= 16) else {
        return Ok(None);
    };
    let next = &polynomial.coefficients()[degree - 1];
    if next.is_zero() {
        return Ok(None);
    }
    let scale = polynomial
        .leading_coefficient()
        .multiply(&Integer::from_u64(degree as u64), run)?;
    let (offset, remainder) = next.negate().divide_floor(&scale, run)?;
    if !remainder.is_zero() || offset.bit_length() > 4 {
        return Ok(None);
    }
    let mut point = None;
    for (i, weight) in weights.iter().enumerate().skip(1) {
        let (value, remainder) = offset.divide_floor(weight, run)?;
        if remainder.is_zero() {
            let mut specialization = vec![Integer::ZERO; weights.len()];
            specialization[i] = value;
            point = Some(specialization);
            break;
        }
    }
    let Some(point) = point else {
        return Ok(None);
    };
    let height = |p: &IntegerPolynomial| {
        p.coefficients()
            .iter()
            .fold(0u64, |cost, c| cost.saturating_add(c.bit_length()))
    };
    let translated = translate(polynomial, &offset, run)?;
    Ok(
        (height(&translated).saturating_mul(2) <= height(polynomial)).then_some(Centered {
            polynomial: translated,
            offset,
            point,
        }),
    )
}

/// Compute p(x + offset) by nested synthetic division. This is a
/// triangular Taylor shift: the successive remainders are the new
/// coefficients, with no division or expansion of multivariate terms.
pub(super) fn translate(
    polynomial: &IntegerPolynomial,
    offset: &Integer,
    run: &Run,
) -> Result<IntegerPolynomial, PolynomialError> {
    if offset.is_zero() || polynomial.is_zero() {
        return Ok(polynomial.clone());
    }
    let mut coefficients = polynomial.coefficients().to_vec();
    let degree = coefficients.len() - 1;
    let positive_unit = *offset == Integer::ONE;
    let negative_unit = offset.to_i64() == Some(-1);
    for first in (0..degree).rev() {
        run.check()?;
        for i in first..degree {
            coefficients[i] = if positive_unit {
                coefficients[i].add(&coefficients[i + 1])
            } else if negative_unit {
                coefficients[i].subtract(&coefficients[i + 1])
            } else {
                coefficients[i].add(&coefficients[i + 1].multiply(offset, run)?)
            };
        }
    }
    Ok(IntegerPolynomial::new(coefficients))
}
