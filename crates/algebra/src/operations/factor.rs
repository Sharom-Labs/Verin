//! `factor`: a product of powers of polynomials over the rationals.
//!
//! The input is read as a fraction `c * p / q` (no common factors are
//! removed first) and `p` and `q` are factored separately; construction
//! then combines equal factors of the two and keeps a guard for each one
//! it cancels. Factors are primitive integer polynomials with positive
//! leading coefficients; the rational constant comes first.
//!
//! Univariate parts are factored into irreducibles over the integers
//! (and so over the rationals, by Gauss's lemma). Multivariate parts are
//! split by content and square-free decomposition only: a multivariate
//! factor need not be irreducible (`x**2 - y**2` stays whole).

use cedar_kernel::{Ctx, Error, Expr, Integer, Rational, Value};

use super::guarded_operation;
use crate::convert::{Generators, Mode, product, to_expression, to_fraction};
use crate::error::from_polynomial;
use crate::guards::removed_definedness;
use crate::ring::{
    IntegerPolynomial, as_univariate, from_univariate, only_variable, primitive_form,
    square_free_decomposition, to_rational,
};

pub(crate) fn factor_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    guarded_operation(ctx, "factor", "factorization", arguments, |value| {
        factor(ctx, value)
    })
}

pub(crate) fn factor(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Vec<Expr>), Error> {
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
    let (numerator_unit, numerator_factors) = factor_polynomial(ctx, &numerator)?;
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
/// each `f` primitive with a positive leading coefficient. Factors in one
/// variable are irreducible; multivariate ones are square-free.
pub(crate) fn factor_polynomial(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
) -> Result<(Integer, Vec<(IntegerPolynomial, u32)>), Error> {
    let (mut unit, square_free) = square_free_decomposition(ctx, polynomial)?;
    let mut factors = Vec::with_capacity(square_free.len());
    for (factor, multiplicity) in square_free {
        let Some(index) = only_variable(&[&factor]) else {
            factors.push((factor, multiplicity));
            continue;
        };
        let factorization = as_univariate(&factor, index)
            .factor(ctx.run())
            .map_err(from_polynomial)?;
        unit = unit.multiply(
            &factorization.content.power(multiplicity, ctx.run())?,
            ctx.run(),
        )?;
        for (piece, inner) in &factorization.factors {
            let inner = u32::try_from(*inner).unwrap_or(u32::MAX);
            factors.push((
                from_univariate(factor.variable_count(), index, piece),
                multiplicity * inner,
            ));
        }
    }
    Ok((unit, factors))
}
