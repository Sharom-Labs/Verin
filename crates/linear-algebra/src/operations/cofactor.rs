//! `cofactor`, `cofactor_matrix`, and `adjugate`.
//!
//! A cofactor is `(−1)^(row+column)` times the determinant of the matrix
//! without that row and column. The adjugate (the transposed cofactor
//! matrix) is division-free: shared minors or a rank-dependent method in
//! the entry domain (see `domain::adjugate`), and Cayley-Hamilton on
//! expressions outside it. Entries are expanded; the matrix's guards carry
//! over.

use verin_kernel::{Ctx, Error, Expr, Value};

use super::determinant::determinant_of;
use super::{elimination_argument, expression, invalid, not_square, size};
use crate::matrix::{Dense, build, with_guards};
use crate::symbolic::berkowitz::{cayley_hamilton_cofactor, characteristic_coefficients};
use crate::symbolic::{expand, integer, negate};

pub(crate) fn cofactor_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (dense, mut guards) = elimination_argument(ctx, "cofactor", arguments, 0)?;
    if !dense.is_square() {
        return Err(not_square("cofactor", &dense));
    }
    let row = size(arguments, 1, "row")?;
    let column = size(arguments, 2, "column")?;
    if row >= dense.rows || column >= dense.columns {
        return Err(invalid(
            if row >= dense.rows { "row" } else { "column" },
            format!(
                "({row}, {column}) is outside this {} × {} matrix; rows and columns count from 0",
                dense.rows, dense.columns
            ),
        ));
    }
    let n = dense.rows;
    let mut entries = Vec::with_capacity((n - 1) * (n - 1));
    for r in (0..n).filter(|&r| r != row) {
        for c in (0..n).filter(|&c| c != column) {
            entries.push(dense.entry(r, c));
        }
    }
    let minor = Dense {
        rows: n - 1,
        columns: n - 1,
        entries,
    };
    let determinant = determinant_of(ctx, &minor)?;
    let value = if (row + column) % 2 == 1 {
        expand(ctx, negate(ctx, determinant)?)?
    } else {
        determinant
    };
    super::keep_entry_domains(ctx, &dense, &[value], &mut guards)?;
    let value = with_guards(ctx, value, &guards)?;
    let output = Value::Expr(value);
    let matrix = expression("cofactor", arguments, 0)?;
    crate::certificates::record(ctx, "cofactor", arguments, &output, "cofactor", || {
        Ok(vec![
            matrix,
            integer(ctx, row as i64)?,
            integer(ctx, column as i64)?,
            value,
        ])
    })?;
    Ok(output)
}

pub(crate) fn adjugate_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    adjugate_or_cofactors(ctx, arguments, "adjugate", false)
}

pub(crate) fn cofactor_matrix_operation(
    ctx: &Ctx<'_>,
    arguments: &[Value],
) -> Result<Value, Error> {
    adjugate_or_cofactors(ctx, arguments, "cofactor_matrix", true)
}

fn adjugate_or_cofactors(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    operation: &str,
    transposed: bool,
) -> Result<Value, Error> {
    let (dense, mut guards) = elimination_argument(ctx, operation, arguments, 0)?;
    if !dense.is_square() {
        return Err(not_square(operation, &dense));
    }
    let n = dense.rows;
    let adjugate = adjugate_of(ctx, &dense)?;
    let entries: Vec<Expr> = if transposed {
        (0..n * n)
            .map(|index| adjugate[(index % n) * n + index / n])
            .collect()
    } else {
        adjugate
    };
    super::keep_entry_domains(ctx, &dense, &entries, &mut guards)?;
    let result = with_guards(ctx, build(ctx, n, n, &entries)?, &guards)?;
    let output = Value::Expr(result);
    let matrix = expression(operation, arguments, 0)?;
    crate::certificates::record(ctx, operation, arguments, &output, operation, || {
        Ok(vec![matrix, result])
    })?;
    Ok(output)
}

/// The adjugate's entries, row-major, expanded.
pub(crate) fn adjugate_of(ctx: &Ctx<'_>, dense: &Dense) -> Result<Vec<Expr>, Error> {
    let n = dense.rows;
    if n == 0 {
        return Ok(Vec::new());
    }
    if n == 1 {
        return Ok(vec![integer(ctx, 1)?]);
    }
    if let Some(entries) = crate::domain::adjugate::adjugate(ctx, dense)? {
        return Ok(entries);
    }
    // M·B = −c_n·I gives adj(M) = (−1)^(n−1)·B.
    let coefficients = characteristic_coefficients(ctx, n, &dense.entries)?;
    let cofactor = cayley_hamilton_cofactor(ctx, n, &dense.entries, &coefficients)?;
    if n % 2 == 1 {
        return Ok(cofactor);
    }
    cofactor
        .into_iter()
        .map(|entry| expand(ctx, negate(ctx, entry)?))
        .collect()
}
