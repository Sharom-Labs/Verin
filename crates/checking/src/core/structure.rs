//! Local Bézout identities and formal partial derivative replay.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_polynomials::{Monomial, PolynomialError};

use super::identity::GaussianPolynomial as Pair;

type Terms<'a> = &'a [(Monomial, Rational)];

fn independent(terms: Terms<'_>, axis: usize) -> bool {
    let mut i = 0;
    let mut zero = true;
    while i < terms.len() && zero {
        zero = terms[i].0.exponents()[axis] == 0;
        i += 1;
    }
    zero
}

/// A common divisor must divide a nonzero polynomial independent of `axis`.
/// Replaying this for every axis rules out every nonconstant common divisor,
/// even when the two inputs do not generate the unit ideal.
pub(crate) fn local_bezout(
    p: &Pair,
    q: &Pair,
    a: &Pair,
    b: &Pair,
    axis: usize,
    run: &Run,
) -> Result<bool, PolynomialError> {
    if axis >= p.real.variable_count() {
        return Ok(false);
    }
    let r = p.multiply(a, run)?.add(&q.multiply(b, run)?, run)?;
    Ok(!r.is_zero() && independent(r.real.terms(), axis) && independent(r.imaginary.terms(), axis))
}

/// Ordinary Bézout witness over the entire ring.
pub(crate) fn bezout(
    p: &Pair,
    q: &Pair,
    a: &Pair,
    b: &Pair,
    one: &Pair,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let r = p.multiply(a, run)?.add(&q.multiply(b, run)?, run)?;
    Ok(r.subtract(one, run)?.is_zero())
}

fn lowered(x: &[u32], y: &[u32], axis: usize, e: u32) -> bool {
    if x.len() != y.len() {
        return false;
    }
    let mut i = 0;
    let mut same = true;
    while i < x.len() && same {
        let want = if i == axis { e } else { x[i] };
        same = y[i] == want;
        i += 1;
    }
    same
}

fn derivative_term(
    term: &(Monomial, Rational),
    out: Terms<'_>,
    axis: usize,
    j: usize,
    run: &Run,
) -> Result<Option<usize>, PolynomialError> {
    let x = term.0.exponents();
    let e = x[axis];
    if e == 0 {
        return Ok(Some(j));
    }
    if j >= out.len() || !lowered(x, out[j].0.exponents(), axis, e - 1) {
        return Ok(None);
    }
    let coefficient = term
        .1
        .multiply(&Rational::from_integer(Integer::from_i64(e as i64)), run)?;
    Ok(if coefficient == out[j].1 {
        Some(j + 1)
    } else {
        None
    })
}

fn derivative_terms(
    terms: Terms<'_>,
    out: Terms<'_>,
    axis: usize,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let (mut i, mut next) = (0, Some(0));
    while i < terms.len() {
        next = match next {
            Some(j) => derivative_term(&terms[i], out, axis, j, run)?,
            None => None,
        };
        i += 1;
    }
    Ok(match next {
        Some(j) => j == out.len(),
        None => false,
    })
}

/// Check `out = ∂_axis p` in the common sparse representation. Deleting one
/// from the same exponent in every retained term preserves the order.
pub(crate) fn partial(
    p: &Pair,
    out: &Pair,
    axis: usize,
    run: &Run,
) -> Result<bool, PolynomialError> {
    if axis >= p.real.variable_count() || axis >= p.imaginary.variable_count() {
        return Ok(false);
    }
    Ok(
        derivative_terms(p.real.terms(), out.real.terms(), axis, run)?
            && derivative_terms(p.imaginary.terms(), out.imaginary.terms(), axis, run)?,
    )
}
