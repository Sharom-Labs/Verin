//! `factor`: a product of powers of polynomials over the rationals.
//!
//! The input is read as a fraction `c * p / q` (no common factors are
//! removed first) and `p` and `q` are factored separately; construction
//! then combines equal factors of the two and keeps a guard for each one
//! it cancels. Factors are primitive integer polynomials with positive
//! leading coefficients; the rational constant comes first.
//!
//! Polynomials are factored into irreducibles over the integers (and so
//! over the rationals, by Gauss's lemma): the polynomial core's
//! univariate factorizer in one variable, its Wang-style evaluation and
//! Hensel lifting in several. Both multiply back before returning.

use verin_kernel::{Ctx, Error, Expr, Integer, Rational, Value};

use super::guarded_operation;
use crate::convert::{Generators, Mode, product, to_expression, to_fraction};
use crate::error::from_polynomial;
use crate::guards::removed_definedness;
use crate::ring::{IntegerPolynomial, primitive_form, to_rational};

pub(crate) fn factor_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let original = super::one_expression("factor", arguments)?;
    guarded_operation(ctx, "factor", "factorization", arguments, |value| {
        factor(ctx, value, original == value)
    })
}

fn factor(ctx: &Ctx<'_>, e: Expr, unguarded: bool) -> Result<(Expr, Vec<Expr>), Error> {
    let generators = Generators::of(ctx, &[e], Mode::Fraction)?;
    let fraction = to_fraction(ctx, &generators, e)?;
    let (numerator_content, numerator) = primitive_form(ctx, &fraction.numerator)?;
    if numerator.is_zero() {
        // Zero wherever the input is defined.
        let (_, denominator) = primitive_form(ctx, &fraction.denominator)?;
        let mut removed = vec![denominator.clone()];
        for polynomial in &fraction.nonzero {
            removed.push(primitive_form(ctx, polynomial)?.1);
        }
        let one = crate::ring::integer_constant(generators.count(), Integer::ONE);
        let guards = removed_definedness(ctx, &generators, &removed, &one)?;
        return Ok((ctx.integer(Integer::ZERO)?, guards));
    }
    let (denominator_content, denominator) = primitive_form(ctx, &fraction.denominator)?;
    let (numerator_unit, numerator_factors) = if unguarded
        && ctx.run().limits().time_limit.is_some()
        && fraction.nonzero.is_empty()
        && denominator.total_degree() == Some(0)
        && denominator_content == Rational::ONE
    {
        factor_with_progress(ctx, &generators, &numerator, &numerator_content)?
    } else {
        factor_polynomial(ctx, &numerator)?
    };
    let (denominator_unit, denominator_factors) = factor_polynomial(ctx, &denominator)?;
    let run = ctx.run();
    let scale = numerator_content
        .multiply(&Rational::from_integer(numerator_unit), run)?
        .divide(
            &denominator_content.multiply(&Rational::from_integer(denominator_unit), run)?,
            run,
        )?;
    let mut parts = Vec::with_capacity(numerator_factors.len() + denominator_factors.len() + 1);
    if scale != Rational::ONE {
        parts.push(ctx.rational(scale)?);
    }
    for (polynomial, multiplicity) in &numerator_factors {
        parts.push(factor_power(
            ctx,
            &generators,
            polynomial,
            i64::from(*multiplicity),
        )?);
    }
    for (polynomial, multiplicity) in &denominator_factors {
        parts.push(factor_power(
            ctx,
            &generators,
            polynomial,
            -i64::from(*multiplicity),
        )?);
    }
    let mut removed = Vec::with_capacity(fraction.nonzero.len());
    for polynomial in &fraction.nonzero {
        removed.push(primitive_form(ctx, polynomial)?.1);
    }
    let guards = removed_definedness(ctx, &generators, &removed, &denominator)?;
    Ok((product(ctx, &parts)?, guards))
}

fn factor_with_progress(
    ctx: &Ctx<'_>,
    generators: &Generators,
    polynomial: &IntegerPolynomial,
    content: &Rational,
) -> Result<(Integer, Vec<(IntegerPolynomial, u32)>), Error> {
    let mut factors = Vec::new();
    let mut remaining = None;
    let result = polynomial.factor_with_progress(
        ctx.run(),
        Some(&mut |factor, rest| {
            factors.push(factor);
            remaining = Some(rest);
        }),
    );
    match result {
        Ok(factorization) => Ok(factors_of(factorization)),
        Err(error) => {
            let error = from_polynomial(error);
            let Some(remaining) = remaining else {
                return Err(error);
            };
            Err(verin_incomplete::publish_partial(
                ctx,
                error,
                |ctx, reason| {
                    let mut parts = vec![ctx.rational(content.clone())?];
                    for factor in &factors {
                        parts.push(factor_power(ctx, generators, factor, 1)?);
                    }
                    let remainder = factor_power(ctx, generators, &remaining, 1)?;
                    let part = verin_incomplete::build(ctx, reason, "factor", &[remainder])?;
                    parts.push(part);
                    Ok((product(ctx, &parts)?, part))
                },
            ))
        }
    }
}

fn factor_power(
    ctx: &Ctx<'_>,
    generators: &Generators,
    polynomial: &IntegerPolynomial,
    power: i64,
) -> Result<Expr, Error> {
    let base = to_expression(ctx, generators, &to_rational(ctx, polynomial)?)?;
    if power == 1 {
        return Ok(base);
    }
    ctx.power(base, ctx.integer(Integer::from_i64(power))?)
}

/// `(u, [(f, m), ...])` with `polynomial = u * Π f**m`: `u` an integer and
/// each `f` irreducible and primitive with a positive leading coefficient.
pub(crate) fn factor_polynomial(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
) -> Result<(Integer, Vec<(IntegerPolynomial, u32)>), Error> {
    let factorization = polynomial.factor(ctx.run()).map_err(from_polynomial)?;
    Ok(factors_of(factorization))
}

fn factors_of(
    factorization: verin_polynomials::MultivariateIntegerFactorization,
) -> (Integer, Vec<(IntegerPolynomial, u32)>) {
    let factors = factorization
        .factors
        .into_iter()
        .map(|(factor, multiplicity)| (factor, u32::try_from(multiplicity).unwrap_or(u32::MAX)))
        .collect();
    (factorization.content, factors)
}
