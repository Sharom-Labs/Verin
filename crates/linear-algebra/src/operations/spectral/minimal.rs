//! The minimal polynomial of a 2×2 matrix is its characteristic polynomial
//! unless the matrix is scalar, when the degree drops from two to one.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Truth};

use super::parameters::{SquareRelation, square_relation};
use crate::matrix::{Dense, Rows};
use crate::operations::invalid;
use crate::symbolic::{
    integer, is_number, mentions,
    reduction_cases::{conjunction, under},
    subtract,
};

pub(super) fn small_symbolic(
    ctx: &Ctx<'_>,
    matrix: &Rows<'_>,
    variable: Expr,
    guards: &[Expr],
) -> Result<Option<Expr>, Error> {
    let size = matrix.len();
    if !matches!(size, 1 | 2) {
        return Ok(None);
    }
    let a = matrix.entry(ctx, 0, 0)?;
    let mut entries = [a; 4];
    if size == 2 {
        entries[1] = matrix.entry(ctx, 0, 1)?;
        entries[2] = matrix.entry(ctx, 1, 0)?;
        entries[3] = matrix.entry(ctx, 1, 1)?;
    }
    let mut nonrational = false;
    for &entry in &entries[..size * size] {
        if is_number(ctx, entry)? {
            continue;
        }
        if !ctx.facts(entry)?.is_finite_scalar() {
            return Ok(None);
        }
        if mentions(ctx, entry, variable)? {
            return Err(invalid(
                "variable",
                "choose a variable distinct from the matrix parameters",
            ));
        }
        nonrational = true;
    }
    if !nonrational {
        return Ok(None);
    }
    let linear = subtract(ctx, variable, a)?;
    if size == 1 {
        return Ok(Some(linear));
    }
    let [_, b, c, d] = entries;
    let zero = integer(ctx, 0)?;
    let scalar = conjunction(
        ctx,
        &[
            ctx.construct_builtin(F::Equal, &[a, d])?,
            ctx.construct_builtin(F::Equal, &[b, zero])?,
            ctx.construct_builtin(F::Equal, &[c, zero])?,
        ],
    )?;
    let decision = scalar_decision(ctx, scalar, guards)?;
    if decision == Truth::True {
        return Ok(Some(linear));
    }
    let trace = ctx.add(a, d)?;
    let det = subtract(ctx, ctx.multiply(a, d)?, ctx.multiply(b, c)?)?;
    let quadratic = ctx.add(
        subtract(
            ctx,
            ctx.power(variable, integer(ctx, 2)?)?,
            ctx.multiply(trace, variable)?,
        )?,
        det,
    )?;
    select_degree(ctx, decision, scalar, linear, quadratic).map(Some)
}

fn scalar_decision(ctx: &Ctx<'_>, scalar: Expr, guards: &[Expr]) -> Result<Truth, Error> {
    match under(ctx, scalar, conjunction(ctx, guards)?)? {
        Some(condition) => verin_core_functions::decide(ctx, condition),
        None => Ok(Truth::Unknown),
    }
}

fn select_degree(
    ctx: &Ctx<'_>,
    decision: Truth,
    scalar: Expr,
    linear: Expr,
    quadratic: Expr,
) -> Result<Expr, Error> {
    match decision {
        Truth::True => Ok(linear),
        Truth::False => Ok(quadratic),
        Truth::Unknown | Truth::UnknownWith(_) => {
            let otherwise = ctx.construct_builtin(F::True, &[])?;
            ctx.construct_builtin(F::Piecewise, &[linear, scalar, quadratic, otherwise])
        }
    }
}

/// The exhibited quadratic annihilator is minimal unless the matrix is
/// scalar. Retain the exact degree-change condition when it is undecided.
pub(super) fn square_relation_minimal(
    ctx: &Ctx<'_>,
    matrix: &Dense,
    variable: Expr,
    guards: &[Expr],
) -> Result<Option<Expr>, Error> {
    if !(3..=8).contains(&matrix.rows) || super::rational_matrix(ctx, matrix)?.is_some() {
        return Ok(None);
    }
    let Some(relation) = square_relation(ctx, matrix)? else {
        return Ok(None);
    };
    let value = matrix.entry(0, 0);
    let zero = integer(ctx, 0)?;
    let mut equations = Vec::new();
    for (i, &entry) in matrix.entries.iter().enumerate() {
        ctx.check()?;
        if mentions(ctx, entry, variable)? {
            return Err(invalid(
                "variable",
                "choose a variable distinct from the matrix parameters",
            ));
        }
        let expected = if i / matrix.rows == i % matrix.rows {
            value
        } else {
            zero
        };
        if entry != expected {
            equations.push(ctx.construct_builtin(F::Equal, &[entry, expected])?);
        }
    }
    let scalar = conjunction(ctx, &equations)?;
    let decision = scalar_decision(ctx, scalar, guards)?;
    let linear = subtract(ctx, variable, value)?;
    if decision == Truth::True {
        return Ok(Some(linear));
    }
    let square = ctx.power(variable, integer(ctx, 2)?)?;
    let quadratic = match relation {
        SquareRelation::Idempotent => subtract(ctx, square, variable)?,
        SquareRelation::ScalarSquare(coefficient) => subtract(ctx, square, coefficient)?,
    };
    select_degree(ctx, decision, scalar, linear, quadratic).map(Some)
}
