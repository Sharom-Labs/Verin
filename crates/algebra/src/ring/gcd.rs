//! Greatest common divisors over the integers.
//!
//! One variable: the core's modular algorithm. Several: the primitive
//! polynomial remainder sequence, recursive in the variables (Geddes,
//! Czapor, and Labahn, Algorithms for Computer Algebra, section 7.2). In
//! `Z[x_v+1, ...][x_v]`, `gcd(a, b) = gcd(cont a, cont b) * pp(last nonzero
//! primitive remainder)`. Slow on large inputs, always exact; a modular or
//! sparse-interpolation gcd is the planned replacement.

use cedar_kernel::{Ctx, Error, Integer};
use cedar_polynomials::{Monomial, MonomialOrder};

use super::IntegerPolynomial;
use super::primitive::{divide_exact, integer_constant};
use super::univariate::{as_univariate, from_univariate, only_variable};
use crate::error::from_polynomial;

/// The greatest common divisor, with the integer content's gcd included
/// and a positive leading coefficient (lexicographic). `gcd(0, 0) = 0`.
pub(crate) fn gcd(
    ctx: &Ctx<'_>,
    left: &IntegerPolynomial,
    right: &IntegerPolynomial,
) -> Result<IntegerPolynomial, Error> {
    let count = left.variable_count();
    if left.is_zero() {
        return Ok(normalize_sign(right));
    }
    if right.is_zero() {
        return Ok(normalize_sign(left));
    }
    if let Some(index) = only_variable(&[left, right]) {
        let (g, _, _) = as_univariate(left, index)
            .gcd(&as_univariate(right, index), ctx.run())
            .map_err(from_polynomial)?;
        return Ok(from_univariate(count, index, &g));
    }
    let Some(variable) = first_variable(&[left, right]) else {
        let g = constant_of(left).gcd(&constant_of(right), ctx.run())?;
        return Ok(integer_constant(count, g));
    };
    let left_content = content_in(ctx, left, variable)?;
    let right_content = content_in(ctx, right, variable)?;
    let content = gcd(ctx, &left_content, &right_content)?;
    let mut a = divide_exact(ctx, left, &left_content)?;
    let mut b = divide_exact(ctx, right, &right_content)?;
    if degree_in(&a, variable) < degree_in(&b, variable) {
        std::mem::swap(&mut a, &mut b);
    }
    let primitive = loop {
        ctx.check()?;
        if degree_in(&b, variable) == 0 {
            // b is primitive and free of the variable, so it is a unit
            // times 1 unless it divides a.
            break integer_constant(count, Integer::ONE);
        }
        let remainder = pseudo_remainder(ctx, &a, &b, variable)?;
        if remainder.is_zero() {
            break b;
        }
        let remainder_content = content_in(ctx, &remainder, variable)?;
        a = b;
        b = divide_exact(ctx, &remainder, &remainder_content)?;
    };
    let product = content
        .multiply(&primitive, ctx.run())
        .map_err(from_polynomial)?;
    Ok(normalize_sign(&product))
}

/// `polynomial` with a positive leading coefficient.
pub(crate) fn normalize_sign(polynomial: &IntegerPolynomial) -> IntegerPolynomial {
    match polynomial.leading_term() {
        Some((_, coefficient)) if coefficient.is_negative() => polynomial.negate(),
        _ => polynomial.clone(),
    }
}

fn constant_of(polynomial: &IntegerPolynomial) -> Integer {
    polynomial
        .terms()
        .first()
        .map_or(Integer::ZERO, |(_, coefficient)| coefficient.clone())
}

/// The smallest variable index either polynomial uses.
fn first_variable(polynomials: &[&IntegerPolynomial]) -> Option<usize> {
    let mut first: Option<usize> = None;
    for polynomial in polynomials {
        for (monomial, _) in polynomial.terms() {
            if let Some(index) = monomial.exponents().iter().position(|&e| e > 0) {
                first = Some(first.map_or(index, |f| f.min(index)));
            }
        }
    }
    first
}

pub(crate) fn degree_in(polynomial: &IntegerPolynomial, variable: usize) -> u32 {
    polynomial
        .terms()
        .iter()
        .map(|(monomial, _)| monomial.exponents()[variable])
        .max()
        .unwrap_or(0)
}

/// The coefficients of `polynomial` in `variable`, by power: polynomials
/// free of the variable.
pub(crate) fn coefficients_in(
    polynomial: &IntegerPolynomial,
    variable: usize,
) -> Result<Vec<(u32, IntegerPolynomial)>, Error> {
    let count = polynomial.variable_count();
    let mut groups: Vec<(u32, Vec<(Monomial, Integer)>)> = Vec::new();
    for (monomial, coefficient) in polynomial.terms() {
        let power = monomial.exponents()[variable];
        let mut exponents = monomial.exponents().to_vec();
        exponents[variable] = 0;
        let term = (Monomial::new(exponents), coefficient.clone());
        match groups.iter_mut().find(|(p, _)| *p == power) {
            Some((_, terms)) => terms.push(term),
            None => groups.push((power, vec![term])),
        }
    }
    groups.sort_by_key(|group| std::cmp::Reverse(group.0));
    groups
        .into_iter()
        .map(|(power, terms)| {
            IntegerPolynomial::new(count, MonomialOrder::Lexicographic, terms)
                .map(|p| (power, p))
                .map_err(from_polynomial)
        })
        .collect()
}

/// The content in `variable`: the gcd of the coefficients, with a positive
/// leading coefficient.
pub(crate) fn content_in(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    variable: usize,
) -> Result<IntegerPolynomial, Error> {
    let mut content =
        IntegerPolynomial::zero(polynomial.variable_count(), MonomialOrder::Lexicographic);
    for (_, coefficient) in coefficients_in(polynomial, variable)? {
        content = gcd(ctx, &content, &coefficient)?;
        if super::is_constant(&content)
            && content.terms().first().is_some_and(|t| t.1 == Integer::ONE)
        {
            break;
        }
    }
    Ok(content)
}

/// `lc(b)^k * a` reduced by `b` in `variable` until its degree is below
/// `b`'s: a multiple of the pseudo-remainder by a power of `lc(b)`.
fn pseudo_remainder(
    ctx: &Ctx<'_>,
    a: &IntegerPolynomial,
    b: &IntegerPolynomial,
    variable: usize,
) -> Result<IntegerPolynomial, Error> {
    let run = ctx.run();
    let count = a.variable_count();
    let divisor_degree = degree_in(b, variable);
    let divisor_leading = leading_coefficient_in(b, variable)?;
    let mut remainder = a.clone();
    while !remainder.is_zero() && degree_in(&remainder, variable) >= divisor_degree {
        ctx.check()?;
        let degree = degree_in(&remainder, variable);
        let leading = leading_coefficient_in(&remainder, variable)?;
        let mut exponents = vec![0; count];
        exponents[variable] = degree - divisor_degree;
        let shift = Monomial::new(exponents);
        let scaled = remainder
            .multiply(&divisor_leading, run)
            .map_err(from_polynomial)?;
        let step = b
            .multiply(&leading, run)
            .map_err(from_polynomial)?
            .multiply_by_term(&shift, &Integer::ONE, run)
            .map_err(from_polynomial)?;
        remainder = scaled.subtract(&step).map_err(from_polynomial)?;
    }
    Ok(remainder)
}

fn leading_coefficient_in(
    polynomial: &IntegerPolynomial,
    variable: usize,
) -> Result<IntegerPolynomial, Error> {
    Ok(coefficients_in(polynomial, variable)?
        .into_iter()
        .next()
        .map(|(_, coefficient)| coefficient)
        .unwrap_or_else(|| {
            IntegerPolynomial::zero(polynomial.variable_count(), MonomialOrder::Lexicographic)
        }))
}
