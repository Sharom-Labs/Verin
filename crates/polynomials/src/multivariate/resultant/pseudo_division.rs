//! Pseudo-division in a main variable: for `a` of degree `m` and `b` of
//! degree `n <= m` with leading coefficient `c`, the unique `q` and `r`
//! with `c**(m - n + 1) * a = q * b + r` and `deg r < n`. Each step
//! multiplies the running remainder by `c` and cancels its leading term,
//! so no division by `c` is needed; the remaining power of `c` is applied
//! at the end. For `m < n` the quotient is zero and the remainder `a`.

use verin_execution::Run;

use super::recursive::{Coefficients, degree, leading, power, scale, trim};
use crate::{MultivariateIntegerPolynomial as Polynomial, PolynomialError};

/// Every coefficient times `factor`, zeros kept (the length matters).
fn scale_all(
    coefficients: &[Polynomial],
    factor: &Polynomial,
    run: &Run,
) -> Result<Coefficients, PolynomialError> {
    let mut result = Vec::with_capacity(coefficients.len());
    for coefficient in coefficients {
        result.push(coefficient.multiply(factor, run)?);
    }
    Ok(result)
}

/// `(q, r)`; `q` only when `want_quotient` (otherwise empty). `divisor` is
/// nonzero.
pub(crate) fn pseudo_divide(
    dividend: &[Polynomial],
    divisor: &[Polynomial],
    want_quotient: bool,
    run: &Run,
) -> Result<(Coefficients, Coefficients), PolynomialError> {
    let Some(n) = degree(divisor) else {
        return Err(PolynomialError::DivisionByZero);
    };
    let Some(m) = degree(dividend) else {
        return Ok((Vec::new(), Vec::new()));
    };
    if m < n {
        return Ok((Vec::new(), dividend.to_vec()));
    }
    let lead = leading(divisor);
    let zero = Polynomial::zero(lead.variable_count(), lead.order());
    let mut quotient = if want_quotient {
        vec![zero; m - n + 1]
    } else {
        Vec::new()
    };
    let mut remainder = dividend.to_vec();
    let mut steps_left = m - n + 1;
    while degree(&remainder).is_some_and(|d| d >= n) {
        run.check()?;
        let shift = remainder.len() - 1 - n;
        let top = leading(&remainder).clone();
        if want_quotient {
            quotient = scale(&quotient, lead, run)?;
            quotient.resize(
                m - n + 1,
                Polynomial::zero(lead.variable_count(), lead.order()),
            );
            quotient[shift] = quotient[shift].add(&top)?;
        }
        // The top coefficient cancels exactly (c * top - top * c), so it
        // is dropped before scaling the rest.
        remainder.pop();
        remainder = scale_all(&remainder, lead, run)?;
        let mut index = 0;
        while index < n {
            let product = top.multiply(&divisor[index], run)?;
            remainder[shift + index] = remainder[shift + index].subtract(&product)?;
            index += 1;
        }
        trim(&mut remainder);
        steps_left -= 1;
    }
    if steps_left > 0 {
        let factor = power(lead, steps_left, run)?;
        remainder = scale(&remainder, &factor, run)?;
        if want_quotient {
            quotient = scale(&quotient, &factor, run)?;
        }
    }
    trim(&mut quotient);
    Ok((quotient, remainder))
}
