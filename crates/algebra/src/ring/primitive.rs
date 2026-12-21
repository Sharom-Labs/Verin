//! Contents and primitive parts, between rational and integer coefficients.

use verin_kernel::{Ctx, Error, Integer, Rational};
use verin_polynomials::{MonomialOrder, MultivariateRationalPolynomial as RationalPolynomial};

use super::IntegerPolynomial;
use crate::error::from_polynomial;

/// `(c, p)` with `polynomial = c * p`, `c > 0` rational and `p` a primitive
/// integer polynomial (the sign stays in `p`). Zero gives `(0, 0)`.
pub(crate) fn primitive_form(
    ctx: &Ctx<'_>,
    polynomial: &RationalPolynomial,
) -> Result<(Rational, IntegerPolynomial), Error> {
    let run = ctx.run();
    let count = polynomial.variable_count();
    if polynomial.is_zero() {
        return Ok((
            Rational::ZERO,
            IntegerPolynomial::zero(count, MonomialOrder::Lexicographic),
        ));
    }
    let mut common = Integer::ONE;
    for (_, coefficient) in polynomial.terms() {
        let denominator = coefficient.denominator();
        if *denominator != Integer::ONE {
            let gcd = common.gcd(denominator, run)?;
            common = common.multiply(&exact_quotient(ctx, denominator, &gcd)?, run)?;
        }
    }
    let mut numerators = Vec::with_capacity(polynomial.terms().len());
    let mut content = Integer::ZERO;
    for (monomial, coefficient) in polynomial.terms() {
        let value = if common == Integer::ONE {
            coefficient.numerator().clone()
        } else {
            let scale = exact_quotient(ctx, &common, coefficient.denominator())?;
            coefficient.numerator().multiply(&scale, run)?
        };
        if content != Integer::ONE {
            content = content.gcd(&value, run)?;
        }
        numerators.push((monomial.clone(), value));
    }
    if content != Integer::ONE {
        for (_, value) in &mut numerators {
            *value = exact_quotient(ctx, value, &content)?;
        }
    }
    let primitive = IntegerPolynomial::new(count, MonomialOrder::Lexicographic, numerators)
        .map_err(from_polynomial)?;
    Ok((Rational::new(content, common, run)?, primitive))
}

/// [`primitive_form`] of a polynomial read over the integers.
pub(crate) fn integer_primitive_form(
    ctx: &Ctx<'_>,
    polynomial: IntegerPolynomial,
) -> Result<(Rational, IntegerPolynomial), Error> {
    let run = ctx.run();
    if polynomial.is_zero() {
        return Ok((Rational::ZERO, polynomial));
    }
    let content = polynomial.content(run)?;
    if content == Integer::ONE {
        return Ok((Rational::ONE, polynomial));
    }
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        terms.push((
            monomial.clone(),
            exact_quotient(ctx, coefficient, &content)?,
        ));
    }
    let primitive = IntegerPolynomial::new(polynomial.variable_count(), polynomial.order(), terms)
        .map_err(from_polynomial)?;
    Ok((Rational::from_integer(content), primitive))
}

pub(crate) fn to_rational(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
) -> Result<RationalPolynomial, Error> {
    let terms = polynomial
        .terms()
        .iter()
        .map(|(monomial, coefficient)| {
            (
                monomial.clone(),
                Rational::from_integer(coefficient.clone()),
            )
        })
        .collect();
    RationalPolynomial::new(
        polynomial.variable_count(),
        polynomial.order(),
        terms,
        ctx.run(),
    )
    .map_err(from_polynomial)
}

pub(crate) fn integer_constant(count: usize, value: Integer) -> IntegerPolynomial {
    let terms = if value.is_zero() {
        Vec::new()
    } else {
        vec![(verin_polynomials::Monomial::one(count), value)]
    };
    IntegerPolynomial::new(count, MonomialOrder::Lexicographic, terms)
        .unwrap_or_else(|_| IntegerPolynomial::zero(count, MonomialOrder::Lexicographic))
}

/// Whether `polynomial` has no variables (zero included).
pub(crate) fn is_constant(polynomial: &IntegerPolynomial) -> bool {
    polynomial.total_degree().unwrap_or(0) == 0
}

pub(crate) fn divide_exact(
    ctx: &Ctx<'_>,
    dividend: &IntegerPolynomial,
    divisor: &IntegerPolynomial,
) -> Result<IntegerPolynomial, Error> {
    dividend
        .divide_exact(divisor, ctx.run())
        .map_err(from_polynomial)
}

pub(crate) fn exact_quotient(
    ctx: &Ctx<'_>,
    dividend: &Integer,
    divisor: &Integer,
) -> Result<Integer, Error> {
    let (quotient, _) = dividend.divide_floor(divisor, ctx.run())?;
    Ok(quotient)
}
