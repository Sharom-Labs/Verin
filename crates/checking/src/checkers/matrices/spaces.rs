//! The checkers of `echelon_form`, `row_space`, and `column_space`, at
//! points where the results' guards hold:
//!
//! | Operation | At each point |
//! |---|---|
//! | `echelon_form` | the result is in row echelon form and has the input's reduced row echelon form |
//! | `row_space` | the vectors have length `n`, and stacked they have the input's reduced form (zero rows dropped) |
//! | `column_space` | the vectors are the input's columns at its pivot columns there |

use verin_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, NodeView, Truth, Value};

use super::super::sampling::{Verdict, check_at_points};
use super::arithmetic::{PointMatrix, row_reduce};
use super::{basis_vector_at, holds, input_at, output_at};

macro_rules! take {
    ($value:expr) => {
        match $value? {
            Ok(value) => value,
            Err(verdict) => return Ok(verdict),
        }
    };
}

pub(crate) fn check_echelon_form(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Value::Expr(result)) = (inputs.first(), output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check_echelon(ctx, *matrix, *result)
}

pub(crate) fn check_echelon(
    ctx: &Ctx<'_>,
    matrix: Expr,
    result: Expr,
) -> Result<EvidenceLevel, Error> {
    let roots = [matrix, result];
    let claim = || ctx.claim_call(BuiltinFunction::Tuple, &roots);
    super::domain::check(ctx, &[matrix], result, "an echelon form")?;
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let run = evaluator.ctx.run();
        let a = take!(input_at(evaluator, matrix));
        let r = take!(output_at(evaluator, result));
        if (r.rows, r.columns) != (a.rows, a.columns) {
            return Ok(Verdict::Fails);
        }
        Ok(holds(
            r.is_echelon() && row_reduce(&r, run)?.reduced == row_reduce(&a, run)?.reduced,
        ))
    })?;
    super::super::finish(ctx, outcome, &roots, claim, "an echelon form")
}

fn check_space(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
    rows: bool,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Value::Expr(space)) = (inputs.first(), output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    super::domain::check(ctx, &[*matrix], *space, "a basis")?;
    let (space, guards): (Expr, &[Expr]) = match ctx.view(*space)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (*space, &[]),
    };
    let head = if rows {
        "row_subspace"
    } else {
        "column_subspace"
    };
    let NodeView::Call {
        function,
        arguments: [basis, source],
    } = ctx.view(space)?
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if Some(function) != ctx.registry().function(head) {
        return Ok(EvidenceLevel::Unsupported);
    }
    let NodeView::Call {
        function,
        arguments: vectors,
    } = ctx.view(*basis)?
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if function != BuiltinFunction::Tuple.id() {
        return Ok(EvidenceLevel::Unsupported);
    }
    check_basis_under(ctx, *matrix, Some(*source), vectors, rows, guards)
}

pub(crate) fn check_row_space(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    check_space(ctx, inputs, output, true)
}

pub(crate) fn check_column_space(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    check_space(ctx, inputs, output, false)
}

/// A row space basis (`rows`) or a column space basis.
pub(crate) fn check_basis(
    ctx: &Ctx<'_>,
    matrix: Expr,
    vectors: &[Expr],
    rows: bool,
) -> Result<EvidenceLevel, Error> {
    check_basis_under(ctx, matrix, None, vectors, rows, &[])
}

fn check_basis_under(
    ctx: &Ctx<'_>,
    matrix: Expr,
    source: Option<Expr>,
    vectors: &[Expr],
    rows: bool,
    guards: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let source = source.filter(|&source| source != matrix);
    let mut roots = vec![matrix];
    roots.extend(source);
    roots.extend_from_slice(vectors);
    roots.extend_from_slice(guards);
    let claim = || ctx.claim_call(BuiltinFunction::Tuple, &roots);
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        if evaluator.all(guards)? != Truth::True {
            return Ok(Verdict::Skip);
        }
        let run = evaluator.ctx.run();
        let a = take!(input_at(evaluator, matrix));
        // The space's source matrix gives its ambient dimension, which an
        // empty basis does not show.
        if let Some(source) = source {
            let space = take!(output_at(evaluator, source));
            let same = if rows {
                space.columns == a.columns
            } else {
                space.rows == a.rows
            };
            if !same {
                return Ok(Verdict::Fails);
            }
        }
        let mut found = Vec::with_capacity(vectors.len());
        for &vector in vectors {
            let v = take!(basis_vector_at(evaluator, vector, rows));
            let shape = if rows { (1, a.columns) } else { (a.rows, 1) };
            if (v.rows, v.columns) != shape {
                return Ok(Verdict::Fails);
            }
            found.push(v);
        }
        if rows {
            let stacked = PointMatrix {
                rows: found.len(),
                columns: a.columns,
                entries: found.into_iter().flat_map(|v| v.entries).collect(),
            };
            return Ok(holds(crate::core::matrix::row_basis(a, stacked, run)?));
        }
        // Columns: they are the input's columns at its pivot columns here.
        let pivots = row_reduce(&a, run)?.pivots;
        if pivots.len() != found.len() {
            return Ok(Verdict::Fails);
        }
        let mut matches = true;
        for (v, &pivot) in found.iter().zip(&pivots) {
            matches &= a.column_is(pivot, v, run)?;
        }
        Ok(holds(matches))
    })?;
    super::super::finish(ctx, outcome, &roots, claim, "a basis")
}
