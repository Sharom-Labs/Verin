//! The subresultant polynomial remainder sequence (Collins 1967; Brown and
//! Traub 1971), in the form of Brown's algorithm as Geddes, Czapor, and
//! Labahn give it (Algorithms for Computer Algebra, algorithm 7.3) and
//! SymPy's `subresultants` returns it: `R_0 = f`, `R_1 = g` with
//! `deg f >= deg g`, then `R_{i+1} = prem(R_{i-1}, R_i) / beta_i`, where the
//! divisors `beta_i` are built from the principal subresultant
//! coefficients `psi_i` so that each `R_{i+1}` is the determinantal
//! subresultant `S_{deg R_i - 1}(f, g)`. Every division is exact.
//!
//! The principal coefficients come out alongside: the last one is the
//! resultant when the sequence ends in a nonzero constant.

use cedar_arithmetic::Integer;
use cedar_execution::Run;

use super::pseudo_division::pseudo_divide;
use super::recursive::{Coefficients, degree, divide, leading, power, scale};
use crate::multivariate::exact_division::divide_exactly;
use crate::{MultivariateIntegerPolynomial as Polynomial, PolynomialError};

/// The sequence and the principal subresultant coefficients.
pub(crate) struct Sequence {
    pub polynomials: Vec<Coefficients>,
    pub principal: Vec<Polynomial>,
}

/// The sequence for `f`, `g` with `deg f >= deg g`, `f` nonzero.
pub(crate) fn sequence(
    f: &[Polynomial],
    g: &[Polynomial],
    run: &Run,
) -> Result<Sequence, PolynomialError> {
    let lead_f = leading(f);
    let count = lead_f.variable_count();
    let order = lead_f.order();
    let one = Polynomial::constant(count, order, Integer::ONE);
    let Some(mut m) = degree(g) else {
        return Ok(Sequence {
            polynomials: vec![f.to_vec()],
            principal: vec![one],
        });
    };
    let n = degree(f).expect("f is nonzero");
    let mut polynomials = vec![f.to_vec(), g.to_vec()];
    let mut d = n - m;
    let sign = if (d + 1).is_multiple_of(2) {
        one.clone()
    } else {
        one.negate()
    };
    let (_, remainder) = pseudo_divide(f, g, false, run)?;
    let mut h = scale(&remainder, &sign, run)?;
    let mut lead = leading(g).clone();
    let mut c = power(&lead, d, run)?;
    let mut principal = vec![one.clone(), c.clone()];
    c = c.negate();
    while let Some(k) = degree(&h) {
        run.check()?;
        polynomials.push(h.clone());
        let previous = polynomials[polynomials.len() - 2].clone();
        d = m - k;
        m = k;
        let beta = lead.negate().multiply(&power(&c, d, run)?, run)?;
        let (_, remainder) = pseudo_divide(&previous, &h, false, run)?;
        let next = divide(&remainder, &beta, run)?;
        lead = leading(&h).clone();
        c = if d > 1 {
            let numerator = power(&lead.negate(), d, run)?;
            let denominator = power(&c, d - 1, run)?;
            exact(&numerator, &denominator, run)?
        } else {
            lead.negate()
        };
        principal.push(c.negate());
        h = next;
    }
    Ok(Sequence {
        polynomials,
        principal,
    })
}

fn exact(
    dividend: &Polynomial,
    divisor: &Polynomial,
    run: &Run,
) -> Result<Polynomial, PolynomialError> {
    if dividend.is_zero() {
        return Ok(dividend.clone());
    }
    divide_exactly(dividend, divisor, run)?.ok_or(PolynomialError::NotDivisible)
}
