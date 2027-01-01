//! `matrix_power(matrix, exponent)`: integer powers of a square matrix.
//!
//! - `exponent = 0` is the identity and `1` the matrix itself;
//! - `exponent ≥ 2` multiplies by repeated squaring, over the entry domain
//!   when the entries are in it (entries expanded), else on expressions
//!   with every product expanded;
//! - a negative exponent is the inverse of the positive power, guarded by
//!   `determinant ≠ 0` (an exactly singular matrix raises
//!   `SingularMatrix`).

use verin_kernel::{Ctx, Error, Expr, Value};

use super::inverse::{check_input_conditions, inverse_of};
use super::{expression, invalid, matrix_argument, not_square};
use crate::matrix::{Dense, build, read_dense, split_guards, with_guards};
use crate::symbolic::{dot, integer};

pub(crate) fn matrix_power_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    if let Some(v) = crate::deferred::shortcut(ctx, "matrix_power", arguments)? {
        return Ok(Value::Expr(v));
    }

    let (mut dense, mut guards) = matrix_argument(ctx, "matrix_power", arguments, 0)?;
    let Some(Value::Integer(exponent)) = arguments.get(1) else {
        return Err(invalid("exponent", "the exponent must be an integer"));
    };
    if !dense.is_square() {
        return Err(not_square("matrix_power", &dense));
    }
    let magnitude = exponent
        .abs()
        .to_i64()
        .and_then(|value| u64::try_from(value).ok())
        .ok_or_else(|| invalid("exponent", "the exponent is too large"))?;
    if exponent.is_negative() {
        super::normalize_entries(ctx, &mut dense, &mut guards)?;
        check_input_conditions(ctx, &dense, &guards)?;
    }
    let result = if exponent.is_negative() {
        let (inverse, added) = inverse_of(ctx, &dense)?;
        guards.extend(added);
        let (inverse, intrinsic) = split_guards(ctx, inverse)?;
        guards.extend(intrinsic);
        if magnitude == 1 {
            inverse
        } else {
            // Only invert once: raising the inverse to a positive power
            // cannot fill a pole or discard the inverse's conditions.
            let inverse = read_dense(ctx, "matrix_power", inverse)?;
            let raised = power_of(ctx, &inverse, magnitude)?;
            let (bare, _) = split_guards(ctx, raised)?;
            let result = read_dense(ctx, "matrix_power", bare)?;
            super::keep_entry_domains(ctx, &inverse, &result.entries, &mut guards)?;
            raised
        }
    } else if magnitude == 0 {
        super::keep_entry_domains(ctx, &dense, &[], &mut guards)?;
        power_of(ctx, &dense, magnitude)?
    } else {
        let raised = power_of(ctx, &dense, magnitude)?;
        if magnitude > 1 {
            // Products can cancel an entry that isn't defined everywhere.
            let (bare, _) = split_guards(ctx, raised)?;
            let result = read_dense(ctx, "matrix_power", bare)?;
            super::keep_entry_domains(ctx, &dense, &result.entries, &mut guards)?;
        }
        raised
    };
    let output = Value::Expr(with_guards(ctx, result, &guards)?);
    let matrix = expression("matrix_power", arguments, 0)?;
    crate::certificates::record(
        ctx,
        "matrix_power",
        arguments,
        &output,
        "matrix_power",
        || Ok(vec![matrix, ctx.integer(exponent.clone())?, result]),
    )?;
    Ok(output)
}

/// `dense^exponent` for a square matrix and `exponent ≥ 0`.
pub(crate) fn power_of(ctx: &Ctx<'_>, dense: &Dense, exponent: u64) -> Result<Expr, Error> {
    let n = dense.rows;
    match exponent {
        0 => {
            let (zero, one) = (integer(ctx, 0)?, integer(ctx, 1)?);
            let mut entries = vec![zero; n * n];
            for index in 0..n {
                entries[index * n + index] = one;
            }
            build(ctx, n, n, &entries)
        }
        1 => build(ctx, n, n, &dense.entries),
        _ => {
            let entries = match crate::domain::power::power(ctx, dense, exponent)? {
                Some(entries) => entries,
                None => expression_power(ctx, n, &dense.entries, exponent)?,
            };
            build(ctx, n, n, &entries)
        }
    }
}

/// Repeated squaring on expressions, each entry expanded.
fn expression_power(
    ctx: &Ctx<'_>,
    n: usize,
    base: &[Expr],
    exponent: u64,
) -> Result<Vec<Expr>, Error> {
    let product = |left: &[Expr], right: &[Expr]| -> Result<Vec<Expr>, Error> {
        let mut result = Vec::with_capacity(n * n);
        for row in 0..n {
            ctx.check()?;
            for column in 0..n {
                result.push(dot(ctx, left, n, row, right, n, column)?);
            }
        }
        Ok(result)
    };
    let mut square = base.to_vec();
    let mut result: Option<Vec<Expr>> = None;
    let mut remaining = exponent;
    loop {
        if remaining & 1 == 1 {
            result = Some(match result {
                None => square.clone(),
                Some(current) => product(&current, &square)?,
            });
        }
        remaining >>= 1;
        if remaining == 0 {
            break;
        }
        square = product(&square, &square)?;
    }
    Ok(result.unwrap_or(square))
}
