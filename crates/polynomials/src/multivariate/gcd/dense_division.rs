//! Exact trial division for dense boxes of word-sized coefficients. Mixed
//! radix exponents turn subtraction of a shifted divisor into updates of a
//! single coefficient buffer. The quotient degree bounds prevent carries
//! between variables. Large or sparse boxes stay on the existing path.

use verin_arithmetic::Integer;
use verin_execution::Run;

use crate::multivariate::variables::degrees;
use crate::{Monomial, MultivariateIntegerPolynomial as Polynomial, PolynomialError};

pub(super) fn quotient(
    a: &Polynomial,
    b: &Polynomial,
    run: &Run,
) -> Result<Option<Polynomial>, PolynomialError> {
    let ceiling = degrees(a);
    let Some(bounds) = ceiling
        .iter()
        .zip(degrees(b))
        .map(|(a, b)| a.checked_sub(b))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let Some(bases) = ceiling
        .iter()
        .map(|&d| (d as usize).checked_add(1))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let Some(size) = bases.iter().try_fold(1_usize, |n, b| n.checked_mul(*b)) else {
        return Ok(None);
    };
    if size > 1 << 19 || size / 12 > a.terms().len() {
        return Ok(None);
    }
    let encode = |m: &Monomial| {
        m.exponents()
            .iter()
            .zip(&bases)
            .fold(0, |n, (e, base)| n * base + *e as usize)
    };
    let Some(divisor) = b
        .terms()
        .iter()
        .map(|(m, c)| c.to_i128().map(|c| (encode(m), c)))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let Some((&(leading_index, leading), row)) = divisor.split_first() else {
        return Ok(None);
    };
    let Some((leading_monomial, _)) = b.terms().first() else {
        return Ok(None);
    };
    run.check()?;
    let mut residual = vec![0_i128; size];
    for (m, c) in a.terms() {
        let Some(c) = c.to_i128() else {
            return Ok(None);
        };
        residual[encode(m)] = c;
    }
    let mut result = Vec::new();
    let mut exponents = vec![0; bases.len()];
    // Track a conservative envelope for every intermediate residual.
    // Each fixed coefficient is hit at most once per quotient term.
    let divisor_bits = divisor
        .iter()
        .map(|(_, c)| i128::BITS - c.unsigned_abs().leading_zeros())
        .max()
        .unwrap_or(0);
    let original_bits = a
        .terms()
        .iter()
        .map(|(_, c)| c.bit_length())
        .max()
        .unwrap_or(0) as u32;
    let mut quotient_bits = 0;
    for index in (0..size).rev() {
        if index % 1024 == 0 {
            run.check()?;
        }
        let value = residual[index];
        if value == 0 {
            continue;
        }
        if index < leading_index || value.checked_rem(leading) != Some(0) {
            return Ok(None);
        }
        let mut code = index;
        for i in (0..bases.len()).rev() {
            let e = (code % bases[i]) as u32;
            code /= bases[i];
            let Some(q) = e.checked_sub(leading_monomial.exponents()[i]) else {
                return Ok(None);
            };
            if q > bounds[i] {
                return Ok(None);
            }
            exponents[i] = q;
        }
        let Some(coefficient) = value.checked_div(leading) else {
            return Ok(None);
        };
        quotient_bits = quotient_bits.max(i128::BITS - coefficient.unsigned_abs().leading_zeros());
        let summands = (result.len() + 1).min(divisor.len());
        let sum_bits = usize::BITS - summands.leading_zeros();
        if (divisor_bits + quotient_bits + sum_bits).max(original_bits) >= 127 {
            return Ok(None);
        }
        let shift = index - leading_index;
        for &(offset, c) in row {
            residual[shift + offset] -= coefficient * c;
        }
        result.push((
            Monomial::from_slice(&exponents),
            Integer::from_i128(coefficient),
        ));
    }
    Ok(Some(Polynomial::from_sorted_terms(
        a.variable_count(),
        a.order(),
        result,
    )))
}
