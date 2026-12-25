//! Bézout coefficients in one variable, for certificates: `s*a + t*b = g`
//! by the extended Euclidean algorithm over the rationals.

use verin_kernel::{Ctx, Error, Rational};
use verin_polynomials::{
    Monomial, MonomialOrder, MultivariateRationalPolynomial as Polynomial, RationalPolynomial,
};

use crate::error::from_polynomial;

/// `(s, t)` with `s*a + t*b = g`, for `a`, `b`, `g` in variable `index`
/// only, `g` a gcd of `a` and `b` (not both zero).
pub(crate) fn bezout(
    ctx: &Ctx<'_>,
    a: &Polynomial,
    b: &Polynomial,
    g: &Polynomial,
    index: usize,
) -> Result<(Polynomial, Polynomial), Error> {
    let run = ctx.run();
    let count = a.variable_count();
    let (mut r0, mut r1) = (dense(a, index)?, dense(b, index)?);
    let (mut s0, mut s1) = (
        RationalPolynomial::constant(Rational::ONE),
        RationalPolynomial::zero(),
    );
    let (mut t0, mut t1) = (
        RationalPolynomial::zero(),
        RationalPolynomial::constant(Rational::ONE),
    );
    while !r1.is_zero() {
        ctx.check()?;
        let (quotient, remainder) = r0
            .divide_with_remainder(&r1, run)
            .map_err(from_polynomial)?;
        let s = s0.subtract(&quotient.multiply(&s1, run)?, run)?;
        let t = t0.subtract(&quotient.multiply(&t1, run)?, run)?;
        (r0, r1) = (r1, remainder);
        (s0, s1) = (s1, s);
        (t0, t1) = (t1, t);
    }
    // r0 = s0*a + t0*b is a gcd; scale it to g.
    let target = dense(g, index)?;
    let scale = target
        .leading_coefficient()
        .divide(&r0.leading_coefficient(), run)?;
    Ok((
        sparse(&s0.scale(&scale, run)?, count, index, ctx)?,
        sparse(&t0.scale(&scale, run)?, count, index, ctx)?,
    ))
}

pub(crate) fn dense(polynomial: &Polynomial, index: usize) -> Result<RationalPolynomial, Error> {
    let degree = polynomial
        .terms()
        .iter()
        .map(|(monomial, _)| monomial.exponents()[index] as usize)
        .max()
        .unwrap_or(0);
    let mut coefficients =
        vec![Rational::ZERO; super::univariate::dense_len(degree, polynomial.terms().len())?];
    for (monomial, coefficient) in polynomial.terms() {
        coefficients[monomial.exponents()[index] as usize] = coefficient.clone();
    }
    Ok(RationalPolynomial::new(coefficients))
}

pub(crate) fn sparse(
    polynomial: &RationalPolynomial,
    count: usize,
    index: usize,
    ctx: &Ctx<'_>,
) -> Result<Polynomial, Error> {
    let mut terms = Vec::new();
    for (power, coefficient) in polynomial.coefficients().iter().enumerate() {
        if coefficient.is_zero() {
            continue;
        }
        let mut exponents = vec![0; count];
        exponents[index] = power as u32;
        terms.push((Monomial::new(exponents), coefficient.clone()));
    }
    Polynomial::new(count, MonomialOrder::Lexicographic, terms, ctx.run()).map_err(from_polynomial)
}
