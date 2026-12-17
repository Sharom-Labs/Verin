//! The checkers of `cofactor`, `cofactor_matrix`, and `adjugate`: at each
//! point where the result's guards hold, every claimed cofactor equals the
//! signed determinant of its minor there, by Gauss-Jordan.

use cedar_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, NodeView, Value};

use super::super::gaussian::Gaussian;
use super::super::sampling::{Verdict, check_at_points};
use super::arithmetic::{PointMatrix, row_reduce};
use super::{holds, input_at, output_at, scalar_at};

macro_rules! take {
    ($value:expr) => {
        match $value? {
            Ok(value) => value,
            Err(verdict) => return Ok(verdict),
        }
    };
}

/// The cofactor of `(row, column)` of a square point matrix.
fn cofactor(
    a: &PointMatrix,
    row: usize,
    column: usize,
    run: &cedar_execution::Run,
) -> Result<Gaussian, Error> {
    let n = a.rows;
    let mut entries = Vec::with_capacity((n - 1) * (n - 1));
    for r in (0..n).filter(|&r| r != row) {
        for c in (0..n).filter(|&c| c != column) {
            entries.push(a.at(r, c).clone());
        }
    }
    let minor = PointMatrix {
        rows: n - 1,
        columns: n - 1,
        entries,
    };
    let determinant = if n == 1 {
        Gaussian::from_i64(1)
    } else {
        row_reduce(&minor, run)?.determinant
    };
    Ok(if (row + column) % 2 == 1 {
        Gaussian {
            real: determinant.real.negate(),
            imaginary: determinant.imaginary.negate(),
        }
    } else {
        determinant
    })
}

pub(crate) fn check_cofactor(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (
        Some(Value::Expr(matrix)),
        Some(Value::Integer(row)),
        Some(Value::Integer(column)),
        Value::Expr(result),
    ) = (inputs.first(), inputs.get(1), inputs.get(2), output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let (Some(row), Some(column)) = (row.to_i64(), column.to_i64()) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check_one(ctx, *matrix, row as usize, column as usize, *result)
}

fn check_one(
    ctx: &Ctx<'_>,
    matrix: Expr,
    row: usize,
    column: usize,
    result: Expr,
) -> Result<EvidenceLevel, Error> {
    let roots = [matrix, result];
    let claim = || -> Result<Expr, Error> {
        let row = ctx.integer(cedar_kernel::Integer::from_i64(row as i64))?;
        let column = ctx.integer(cedar_kernel::Integer::from_i64(column as i64))?;
        ctx.construct_builtin(BuiltinFunction::Tuple, &[matrix, row, column, result])
    };
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let run = evaluator.ctx.run();
        let a = take!(input_at(evaluator, matrix));
        let value = take!(scalar_at(evaluator, result));
        if a.rows != a.columns || row >= a.rows || column >= a.columns {
            return Ok(Verdict::Fails);
        }
        Ok(holds(cofactor(&a, row, column, run)? == value))
    })?;
    super::super::finish(ctx, outcome, &roots, claim, "a cofactor")
}

/// The certificate payload `[matrix, row, column, value]`.
pub(crate) fn check_cofactor_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let [matrix, row, column, value] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    let index = |e: Expr| -> Result<Option<usize>, Error> {
        Ok(match ctx.view(e)? {
            NodeView::Integer(value) => value.to_i64().map(|v| v as usize),
            _ => None,
        })
    };
    let (Some(row), Some(column)) = (index(*row)?, index(*column)?) else {
        return Ok(EvidenceLevel::Failed);
    };
    check_one(ctx, *matrix, row, column, *value)
}

/// `adjugate` (`transposed` false) or `cofactor_matrix`.
pub(crate) fn check_cofactors(
    ctx: &Ctx<'_>,
    matrix: Expr,
    result: Expr,
    transposed: bool,
) -> Result<EvidenceLevel, Error> {
    let roots = [matrix, result];
    let claim = || ctx.construct_builtin(BuiltinFunction::Tuple, &roots);
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let run = evaluator.ctx.run();
        let a = take!(input_at(evaluator, matrix));
        let r = take!(output_at(evaluator, result));
        if a.rows != a.columns || (r.rows, r.columns) != (a.rows, a.columns) {
            return Ok(Verdict::Fails);
        }
        for row in 0..a.rows {
            for column in 0..a.columns {
                let (i, j) = if transposed {
                    (row, column)
                } else {
                    (column, row)
                };
                if *r.at(row, column) != cofactor(&a, i, j, run)? {
                    return Ok(Verdict::Fails);
                }
            }
        }
        Ok(Verdict::Holds)
    })?;
    super::super::finish(ctx, outcome, &roots, claim, "a cofactor matrix")
}

pub(crate) fn check_adjugate(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Value::Expr(result)) = (inputs.first(), output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check_cofactors(ctx, *matrix, *result, false)
}

pub(crate) fn check_cofactor_matrix(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Value::Expr(result)) = (inputs.first(), output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check_cofactors(ctx, *matrix, *result, true)
}
