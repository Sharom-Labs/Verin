//! Square-free decomposition over the integers (Yun's algorithm in the
//! first variable, contents decomposed recursively).

use cedar_kernel::{Ctx, Error, Integer};

use super::IntegerPolynomial;
use super::gcd::{content_in, degree_in, gcd};
use super::primitive::{divide_exact, is_constant};
use crate::error::from_polynomial;

/// `(c, [(f, m), ...])` with `polynomial = c * Π f**m`, `c` an integer,
/// and each `f` primitive, square-free, of positive degree, with a
/// positive leading coefficient. The `f` of one multiplicity are pairwise
/// coprime; factors of the content come first.
pub(crate) fn square_free_decomposition(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
) -> Result<(Integer, Vec<(IntegerPolynomial, u32)>), Error> {
    let mut factors = Vec::new();
    let constant = decompose(ctx, polynomial, &mut factors)?;
    Ok((constant, factors))
}

fn decompose(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    factors: &mut Vec<(IntegerPolynomial, u32)>,
) -> Result<Integer, Error> {
    ctx.check()?;
    if is_constant(polynomial) {
        return Ok(polynomial
            .terms()
            .first()
            .map_or(Integer::ZERO, |(_, c)| c.clone()));
    }
    let variable = polynomial
        .terms()
        .iter()
        .filter_map(|(monomial, _)| monomial.exponents().iter().position(|&e| e > 0))
        .min()
        .unwrap_or(0);
    let content = content_in(ctx, polynomial, variable)?;
    let primitive = divide_exact(ctx, polynomial, &content)?;
    let constant = decompose(ctx, &content, factors)?;
    yun(ctx, &primitive, variable, factors)?;
    // `primitive` is the product of the new factors up to a sign.
    let negative = primitive
        .leading_term()
        .is_some_and(|(_, c)| c.is_negative());
    Ok(if negative {
        constant.negate()
    } else {
        constant
    })
}

fn yun(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    variable: usize,
    factors: &mut Vec<(IntegerPolynomial, u32)>,
) -> Result<(), Error> {
    let run = ctx.run();
    let derivative = polynomial
        .derivative(variable, run)
        .map_err(from_polynomial)?;
    let common = gcd(ctx, polynomial, &derivative)?;
    let mut rest = divide_exact(ctx, polynomial, &common)?;
    let mut difference = divide_exact(ctx, &derivative, &common)?
        .subtract(&rest.derivative(variable, run).map_err(from_polynomial)?)
        .map_err(from_polynomial)?;
    let mut multiplicity = 1;
    while degree_in(&rest, variable) > 0 {
        ctx.check()?;
        let factor = gcd(ctx, &rest, &difference)?;
        rest = divide_exact(ctx, &rest, &factor)?;
        difference = divide_exact(ctx, &difference, &factor)?
            .subtract(&rest.derivative(variable, run).map_err(from_polynomial)?)
            .map_err(from_polynomial)?;
        if !is_constant(&factor) {
            factors.push((factor, multiplicity));
        }
        multiplicity += 1;
    }
    Ok(())
}
