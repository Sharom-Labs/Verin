//! `determinant`: Bareiss over the integers for numbers-only matrices
//! (rows cleared of denominators), exact polynomial arithmetic for
//! readable entries, and Berkowitz for the remaining expressions.
//! The result is expanded; the matrix's guards carry over.

use verin_kernel::{Ctx, Error, Expr, Value};

use super::{elimination_argument, not_square, rational_expression, rational_matrix};
use crate::exact;
use crate::matrix::{Dense, split_guards, with_guards};
use crate::symbolic::berkowitz::{characteristic_coefficients, determinant_from};

pub(crate) fn determinant_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    if let Some(v) = crate::deferred::shortcut(ctx, "determinant", arguments)? {
        return Ok(Value::Expr(v));
    }

    let (dense, mut guards) = elimination_argument(ctx, "determinant", arguments, 0)?;
    if !dense.is_square() {
        return Err(not_square("determinant", &dense));
    }
    let value = determinant_of(ctx, &dense)?;
    // A determinant normalized to zero may have erased entry expressions
    // whose definedness must still be retained.
    guards.extend(verin_core_functions::generator_guards(
        ctx,
        &dense.entries,
        &[value],
    )?);
    let value = with_guards(ctx, value, &guards)?;
    let output = Value::Expr(value);
    let matrix = super::expression("determinant", arguments, 0)?;
    crate::certificates::record(
        ctx,
        "determinant",
        arguments,
        &output,
        "determinant",
        || Ok(vec![matrix, value]),
    )?;
    Ok(output)
}

/// The determinant of a square explicit matrix, expanded.
pub(crate) fn determinant_of(ctx: &Ctx<'_>, dense: &Dense) -> Result<Expr, Error> {
    // Triangular rational matrices need no elimination. Check both orientations.
    let mut upper = true;
    let mut lower = true;
    'triangular: for i in 0..dense.rows {
        for j in 0..i {
            upper = upper && crate::symbolic::is_zero(ctx, dense.entry(i, j))?;
            lower = lower && crate::symbolic::is_zero(ctx, dense.entry(j, i))?;
            if !upper && !lower {
                break 'triangular;
            }
        }
    }
    if (upper || lower)
        && dense
            .entries
            .iter()
            .all(|&e| crate::symbolic::is_number(ctx, e) == Ok(true))
    {
        let mut d = crate::symbolic::integer(ctx, 1)?;
        for i in 0..dense.rows {
            d = ctx.multiply(d, dense.entry(i, i))?;
        }
        return Ok(d);
    }
    if let Some(matrix) = rational_matrix(ctx, dense)? {
        let value = exact::rational::determinant(&matrix, ctx.run())?;
        return rational_expression(ctx, &value);
    }
    if let Some(value) = crate::domain::compute::determinant(ctx, dense)? {
        return Ok(value);
    }
    let coefficients = characteristic_coefficients(ctx, dense.rows, &dense.entries)?;
    normalize_zero(ctx, determinant_from(ctx, dense.rows, &coefficients)?)
}

/// Normalize a determinant outside the rational and ordinary polynomial
/// paths, retaining the conditions of its original expression.
pub(crate) fn normalize_zero(ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
    let (bare, guards) = split_guards(ctx, value)?;
    if super::inverse::determinant_is_zero(ctx, bare)? {
        with_guards(ctx, crate::symbolic::integer(ctx, 0)?, &guards)
    } else {
        Ok(value)
    }
}
