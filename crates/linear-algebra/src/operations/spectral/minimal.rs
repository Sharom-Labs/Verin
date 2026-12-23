//! The minimal polynomial of a 2×2 matrix is its characteristic polynomial
//! unless the matrix is scalar, when the degree drops from two to one.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, NodeView, Truth};

use crate::matrix::Rows;
use crate::operations::invalid;
use crate::symbolic::{
    integer,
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
    let mut symbolic = false;
    for &entry in &entries[..size * size] {
        match ctx.view(entry)? {
            NodeView::Integer(_) | NodeView::Rational(_) => (),
            NodeView::Symbol(_) if ctx.facts(entry)?.is_finite_scalar() => symbolic = true,
            _ => return Ok(None),
        }
    }
    if !symbolic {
        return Ok(None);
    }
    if entries.contains(&variable) {
        return Err(invalid(
            "variable",
            "choose a variable distinct from the matrix parameters",
        ));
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
    let decision = match under(ctx, scalar, conjunction(ctx, guards)?)? {
        Some(condition) => verin_core_functions::decide(ctx, condition)?,
        None => Truth::Unknown,
    };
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
    if decision == Truth::False {
        return Ok(Some(quadratic));
    }
    let otherwise = ctx.construct_builtin(F::True, &[])?;
    ctx.construct_builtin(F::Piecewise, &[linear, scalar, quadratic, otherwise])
        .map(Some)
}
