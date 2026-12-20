//! A cheap sufficient test for irreducibility, so a quotient whose
//! denominator passes needs no gcd: its gcd with any numerator is 1 unless
//! the denominator divides the numerator.
//!
//! A primitive polynomial `p = a·v + b` of degree 1 in some variable `v`,
//! with `gcd(a, b) = 1`, is irreducible over the integers (a primitive
//! polynomial of degree 1 over the unique factorization domain
//! `ℤ[other variables]`). Coprimality of `a` and `b` is decided only in easy
//! cases: one of them a monomial (its variables must not divide every term
//! of the other; the integer parts are coprime because `p` is primitive),
//! or one of them, after its content, itself passing this test and not
//! dividing the other. Otherwise the test answers "not known".
//!
//! Determinants of matrices with many independent symbols are typically
//! linear in each symbol, so the test settles them without a gcd.

use verin_execution::Run;
use verin_kernel::{Error, Integer};
use verin_polynomials::{Monomial, MultivariateIntegerPolynomial, PolynomialError};

/// Nesting depth: each level removes one variable, and a few suffice for
/// the polynomials met in practice.
const DEPTH: usize = 6;

/// Whether `p` (primitive, nonconstant) is certainly irreducible.
pub(crate) fn is_irreducible(p: &MultivariateIntegerPolynomial, run: &Run) -> Result<bool, Error> {
    irreducible(p, run, DEPTH)
}

/// For a primitive polynomial in two variables, linearity in either
/// variable reduces the irreducibility question to a univariate gcd.
/// A higher-degree polynomial in its sole variable is left undecided.
pub(crate) fn small_factor_is_irreducible(
    p: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<bool, Error> {
    if p.total_degree() == Some(1) {
        return Ok(true);
    }
    let mut variables = (0..p.variable_count()).filter_map(|v| {
        let d = degree(p, v);
        (d != 0).then_some((v, d))
    });
    let (Some(first), Some(second), None) = (variables.next(), variables.next(), variables.next())
    else {
        return Ok(false);
    };
    for (v, d) in [first, second] {
        if d == 1 {
            let (a, b) = split(p, v)?;
            let (gcd, _, _) = a
                .gcd(&b, run)
                .map_err(super::lowest_terms::from_polynomial)?;
            return Ok(gcd.total_degree() == Some(0));
        }
    }
    Ok(false)
}

fn irreducible(p: &MultivariateIntegerPolynomial, run: &Run, depth: usize) -> Result<bool, Error> {
    if depth == 0 || p.total_degree().unwrap_or(0) == 0 {
        return Ok(false);
    }
    for variable in 0..p.variable_count() {
        if degree(p, variable) != 1 {
            continue;
        }
        let (a, b) = split(p, variable)?;
        if b.is_zero() {
            // p = a·v: irreducible only if a is a unit.
            return Ok(a.total_degree() == Some(0) && is_unit(&a));
        }
        if coprime(&a, &b, run, depth)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn is_unit(p: &MultivariateIntegerPolynomial) -> bool {
    p.terms()
        .first()
        .is_some_and(|(_, value)| value.abs() == Integer::ONE)
}

/// Whether `gcd(a, b) = 1`, both nonzero and parts of a primitive
/// polynomial (so their integer contents are coprime).
fn coprime(
    a: &MultivariateIntegerPolynomial,
    b: &MultivariateIntegerPolynomial,
    run: &Run,
    depth: usize,
) -> Result<bool, Error> {
    for (single, other) in [(a, b), (b, a)] {
        if let [(monomial, _)] = single.terms() {
            return Ok(!shares_variable(monomial, other));
        }
    }
    for (first, second) in [(a, b), (b, a)] {
        let content = first.content(run)?;
        let primitive = divide_content(first, &content, run)?;
        if irreducible(&primitive, run, depth - 1)? {
            return Ok(!divides(&primitive, second, run)?);
        }
    }
    Ok(false)
}

/// Whether some variable of `monomial` divides every term of `other`.
fn shares_variable(monomial: &Monomial, other: &MultivariateIntegerPolynomial) -> bool {
    monomial
        .exponents()
        .iter()
        .enumerate()
        .any(|(variable, &exponent)| {
            exponent > 0
                && other
                    .terms()
                    .iter()
                    .all(|(term, _)| term.exponents()[variable] > 0)
        })
}

/// Whether `divisor` divides `dividend` exactly.
pub(crate) fn divides(
    divisor: &MultivariateIntegerPolynomial,
    dividend: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<bool, Error> {
    // An exact polynomial division remains exact after substituting one
    // for every generator. A failure here proves nondivisibility without
    // expanding a polynomial remainder. Units give no information.
    if divisor.terms().len() >= 8 && dividend.terms().len() >= 8 {
        run.check()?;
        let at_ones = |p: &MultivariateIntegerPolynomial| {
            p.terms()
                .iter()
                .fold(Integer::ZERO, |sum, (_, c)| sum.add(c))
        };
        let bottom = at_ones(divisor);
        if bottom.bit_length() != 1 {
            let top = at_ones(dividend);
            let fails = if bottom.is_zero() {
                !top.is_zero()
            } else {
                let (_, remainder) = top.divide_floor(&bottom, run)?;
                !remainder.is_zero()
            };
            if fails {
                return Ok(false);
            }
        }
    }
    // Evaluation at one can erase all distinctions between monomials of
    // the same degree. Try an additional bounded integer point when the
    // exact division could touch many pairs of terms.
    if divisor.terms().len().saturating_mul(dividend.terms().len()) >= 256 {
        run.check()?;
        for seed in 0..2 {
            if let Some(bottom) = at_small_point(divisor, seed)
                && bottom != 1
                && bottom != -1
                && let Some(top) = at_small_point(dividend, seed)
                && if bottom == 0 {
                    top != 0
                } else {
                    top % bottom != 0
                }
            {
                return Ok(false);
            }
        }
    }
    match dividend.divide_exact(divisor, run) {
        Ok(_) => Ok(true),
        Err(PolynomialError::NotDivisible) => Ok(false),
        Err(error) => Err(super::lowest_terms::from_polynomial(error)),
    }
}

/// Substitute different small powers of two for the variables. Overflow
/// is inconclusive, never evidence that a division would fail.
fn at_small_point(p: &MultivariateIntegerPolynomial, seed: usize) -> Option<i128> {
    p.terms()
        .iter()
        .try_fold(0i128, |sum, (monomial, coefficient)| {
            let shift: u64 = monomial
                .exponents()
                .iter()
                .enumerate()
                .map(|(i, &power)| u64::from(power) * (1 + ((i + seed) % 3) as u64))
                .sum();
            if shift >= 127 {
                return None;
            }
            sum.checked_add(coefficient.to_i128()?.checked_mul(1i128 << shift)?)
        })
}

fn degree(p: &MultivariateIntegerPolynomial, variable: usize) -> u32 {
    p.terms()
        .iter()
        .map(|(monomial, _)| monomial.exponents()[variable])
        .max()
        .unwrap_or(0)
}

/// `p = a·v + b` for a `p` of degree 1 in `v`: `(a, b)`.
fn split(
    p: &MultivariateIntegerPolynomial,
    variable: usize,
) -> Result<(MultivariateIntegerPolynomial, MultivariateIntegerPolynomial), Error> {
    let (mut linear, mut rest) = (Vec::new(), Vec::new());
    for (monomial, value) in p.terms() {
        if monomial.exponents()[variable] == 1 {
            linear.push((monomial.with_exponent(variable, 0), value.clone()));
        } else {
            rest.push((monomial.clone(), value.clone()));
        }
    }
    let build = |terms| {
        MultivariateIntegerPolynomial::new(p.variable_count(), p.order(), terms)
            .map_err(super::lowest_terms::from_polynomial)
    };
    Ok((build(linear)?, build(rest)?))
}

fn divide_content(
    p: &MultivariateIntegerPolynomial,
    content: &Integer,
    run: &Run,
) -> Result<MultivariateIntegerPolynomial, Error> {
    if *content == Integer::ONE {
        return Ok(p.clone());
    }
    let mut terms = Vec::with_capacity(p.terms().len());
    for (monomial, value) in p.terms() {
        let (quotient, _) = value.divide_floor(content, run)?;
        terms.push((monomial.clone(), quotient));
    }
    MultivariateIntegerPolynomial::new(p.variable_count(), p.order(), terms)
        .map_err(super::lowest_terms::from_polynomial)
}
