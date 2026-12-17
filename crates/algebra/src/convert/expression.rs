//! Back from polynomials to canonical expressions.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, Rational};
use cedar_polynomials::{Monomial, MultivariateRationalPolynomial as Polynomial};

use super::Generators;

/// The expanded sum of `polynomial`'s terms over `generators`.
pub(crate) fn to_expression(
    ctx: &Ctx<'_>,
    generators: &Generators,
    polynomial: &Polynomial,
) -> Result<Expr, Error> {
    let terms = polynomial.terms();
    let mut parts = Vec::with_capacity(terms.len());
    for (monomial, coefficient) in terms {
        ctx.check()?;
        parts.push(term_expression(ctx, generators, monomial, coefficient)?);
    }
    match parts.as_slice() {
        [] => ctx.integer(Integer::ZERO),
        [single] => Ok(*single),
        _ => ctx.construct_builtin(BuiltinFunction::Add, &parts),
    }
}

/// `coefficient * monomial`.
fn term_expression(
    ctx: &Ctx<'_>,
    generators: &Generators,
    monomial: &Monomial,
    coefficient: &Rational,
) -> Result<Expr, Error> {
    let mut factors = Vec::with_capacity(monomial.exponents().len() + 1);
    if *coefficient != Rational::ONE {
        factors.push(ctx.rational(coefficient.clone())?);
    }
    push_powers(ctx, generators, monomial, &mut factors)?;
    product(ctx, &factors)
}

/// The product of the generators' powers in `monomial`.
pub(crate) fn monomial_expression(
    ctx: &Ctx<'_>,
    generators: &Generators,
    monomial: &Monomial,
) -> Result<Expr, Error> {
    let mut factors = Vec::with_capacity(monomial.exponents().len());
    push_powers(ctx, generators, monomial, &mut factors)?;
    product(ctx, &factors)
}

fn push_powers(
    ctx: &Ctx<'_>,
    generators: &Generators,
    monomial: &Monomial,
    factors: &mut Vec<Expr>,
) -> Result<(), Error> {
    for (index, &exponent) in monomial.exponents().iter().enumerate() {
        let generator = generators.expressions[index];
        match exponent {
            0 => {}
            1 => factors.push(generator),
            _ => factors.push(ctx.power(
                generator,
                ctx.integer(Integer::from_i64(i64::from(exponent)))?,
            )?),
        }
    }
    Ok(())
}

pub(crate) fn product(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Expr, Error> {
    match factors {
        [] => ctx.integer(Integer::ONE),
        [single] => Ok(*single),
        _ => ctx.construct_builtin(BuiltinFunction::Multiply, factors),
    }
}

pub(crate) fn sum(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Expr, Error> {
    match terms {
        [] => ctx.integer(Integer::ZERO),
        [single] => Ok(*single),
        _ => ctx.construct_builtin(BuiltinFunction::Add, terms),
    }
}
