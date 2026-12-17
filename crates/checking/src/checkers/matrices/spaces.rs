//! The checkers of `echelon_form`, `row_space`, and `column_space`, at
//! points where the results' guards hold:
//!
//! | Operation | At each point |
//! |---|---|
//! | `echelon_form` | the result is in row echelon form and has the input's reduced row echelon form |
//! | `row_space` | the vectors are `1 × n`, and stacked they have the input's reduced form (zero rows dropped) |
//! | `column_space` | the vectors are the input's columns at its pivot columns there |

use cedar_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, Value};

use super::super::sampling::{Verdict, check_at_points};
use super::arithmetic::{PointMatrix, row_reduce};
use super::{holds, input_at, output_at};

macro_rules! take {
    ($value:expr) => {
        match $value? {
            Ok(value) => value,
            Err(verdict) => return Ok(verdict),
        }
    };
}

/// Whether each nonzero row starts right of the row above, zero rows last.
fn is_echelon(matrix: &PointMatrix) -> bool {
    let mut previous: Option<usize> = None;
    let mut seen_zero = false;
    for row in 0..matrix.rows {
        let lead = (0..matrix.columns).find(|&column| !matrix.at(row, column).is_zero());
        match lead {
            None => seen_zero = true,
            Some(column) => {
                if seen_zero || previous.is_some_and(|above| column <= above) {
                    return false;
                }
                previous = Some(column);
            }
        }
    }
    true
}

/// The rows of the reduced form that are not zero.
fn nonzero_reduced(matrix: &PointMatrix, run: &cedar_execution::Run) -> Result<PointMatrix, Error> {
    let reduction = row_reduce(matrix, run)?;
    let rank = reduction.pivots.len();
    Ok(PointMatrix {
        rows: rank,
        columns: matrix.columns,
        entries: reduction.reduced.entries[..rank * matrix.columns].to_vec(),
    })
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
    let claim = || ctx.construct_builtin(BuiltinFunction::Tuple, &roots);
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let run = evaluator.ctx.run();
        let a = take!(input_at(evaluator, matrix));
        let r = take!(output_at(evaluator, result));
        if (r.rows, r.columns) != (a.rows, a.columns) {
            return Ok(Verdict::Fails);
        }
        Ok(holds(
            is_echelon(&r) && row_reduce(&r, run)?.reduced == row_reduce(&a, run)?.reduced,
        ))
    })?;
    super::super::finish(ctx, outcome, &roots, claim, "an echelon form")
}

fn vectors_of(output: &Value) -> Option<Vec<Expr>> {
    let Value::List(items) = output else {
        return None;
    };
    items
        .iter()
        .map(|item| match item {
            Value::Expr(e) => Some(*e),
            _ => None,
        })
        .collect()
}

pub(crate) fn check_row_space(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Some(vectors)) = (inputs.first(), vectors_of(output)) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check_basis(ctx, *matrix, &vectors, true)
}

pub(crate) fn check_column_space(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Some(vectors)) = (inputs.first(), vectors_of(output)) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check_basis(ctx, *matrix, &vectors, false)
}

/// A row space basis (`rows`) or a column space basis.
pub(crate) fn check_basis(
    ctx: &Ctx<'_>,
    matrix: Expr,
    vectors: &[Expr],
    rows: bool,
) -> Result<EvidenceLevel, Error> {
    let mut roots = vec![matrix];
    roots.extend_from_slice(vectors);
    let claim = || ctx.construct_builtin(BuiltinFunction::Tuple, &roots);
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let run = evaluator.ctx.run();
        let a = take!(input_at(evaluator, matrix));
        let mut found = Vec::with_capacity(vectors.len());
        for &vector in vectors {
            let v = take!(output_at(evaluator, vector));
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
            let independent = row_reduce(&stacked, run)?.pivots.len() == vectors.len();
            return Ok(holds(
                independent && nonzero_reduced(&stacked, run)? == nonzero_reduced(&a, run)?,
            ));
        }
        // Columns: they are the input's columns at its pivot columns here.
        let pivots = row_reduce(&a, run)?.pivots;
        if pivots.len() != found.len() {
            return Ok(Verdict::Fails);
        }
        let mut matches = true;
        for (v, &pivot) in found.iter().zip(&pivots) {
            matches &= (0..a.rows).all(|row| v.at(row, 0) == a.at(row, pivot));
        }
        Ok(holds(matches))
    })?;
    super::super::finish(ctx, outcome, &roots, claim, "a basis")
}
