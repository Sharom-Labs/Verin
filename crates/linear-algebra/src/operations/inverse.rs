//! `inverse`: Gauss-Jordan over the rationals for numbers-only matrices;
//! otherwise the Cayley-Hamilton adjugate over the determinant, each entry
//! in lowest terms, guarded by `determinant ≠ 0` unless the determinant is
//! a nonzero constant. An exactly singular matrix raises `SingularMatrix`.
//!
//! Inversion also preserves input-entry domains and the conditions found
//! when cancelling each entry. Nonsingularity does not exclude input poles.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Value};

use super::{from_rational, matrix_argument, not_square, rational_matrix};
use crate::exact;
use crate::matrix::{Dense, build, with_guards};
use crate::symbolic::berkowitz::{
    cayley_hamilton_cofactor, characteristic_coefficients, determinant_from,
};
use crate::symbolic::{cancel, divide, is_zero, negate, nonzero_condition};

pub(crate) fn singular() -> Error {
    Error::new(
        ErrorKind::SingularMatrix,
        "the matrix is singular (its determinant is 0), so it has no inverse; linear_solve and null_space handle singular systems",
    )
}

pub(crate) fn inverse_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    if let Some(v) = crate::deferred::shortcut(ctx, "inverse", arguments)? {
        return Ok(Value::Expr(v));
    }

    let (dense, mut guards) = matrix_argument(ctx, "inverse", arguments, 0)?;
    if !dense.is_square() {
        return Err(not_square("inverse", &dense));
    }
    let (inverse, added) = inverse_of(ctx, &dense)?;
    guards.extend(added);
    let inverse = with_guards(ctx, inverse, &guards)?;
    let output = Value::Expr(inverse);
    let matrix = super::expression("inverse", arguments, 0)?;
    crate::certificates::record(ctx, "inverse", arguments, &output, "inverse", || {
        Ok(vec![matrix, inverse])
    })?;
    Ok(output)
}

/// The inverse and the guards it needs.
pub(crate) fn inverse_of(ctx: &Ctx<'_>, dense: &Dense) -> Result<(Expr, Vec<Expr>), Error> {
    if let Some(matrix) = rational_matrix(ctx, dense)? {
        // A two-row inverse needs only one reciprocal and the scaled
        // adjugate, not a reduced matrix, a transform and a pivot list.
        if matrix.rows == 2 && matrix.columns == 2 {
            let e = &matrix.entries;
            let run = ctx.run();
            let det = e[0]
                .multiply(&e[3], run)?
                .subtract(&e[1].multiply(&e[2], run)?, run)?;
            if det.is_zero() {
                return Err(singular());
            }
            let scale = det.reciprocal()?;
            let mut inverse = matrix;
            inverse.entries.swap(0, 3);
            for (i, v) in inverse.entries.iter_mut().enumerate() {
                *v = v.multiply(&scale, ctx.run())?;
                if i == 1 || i == 2 {
                    *v = v.negate()
                }
            }
            return Ok((from_rational(ctx, &inverse)?, Vec::new()));
        }
        let inverse = exact::rational::inverse(&matrix, ctx.run())?.ok_or_else(singular)?;
        return Ok((from_rational(ctx, &inverse)?, Vec::new()));
    }
    let n = dense.rows;
    if let Some((entries, guards)) = crate::domain::compute::inverse(ctx, dense)? {
        return guarded_entries(ctx, dense, &entries, guards);
    }
    let coefficients = characteristic_coefficients(ctx, n, &dense.entries)?;
    let determinant = determinant_from(ctx, n, &coefficients)?;
    if is_zero(ctx, determinant)? {
        return Err(singular());
    }
    // M · B = −c_n · I, so M⁻¹ = B / (−c_n).
    let cofactor = cayley_hamilton_cofactor(ctx, n, &dense.entries, &coefficients)?;
    let scale = negate(ctx, coefficients[n])?;
    let mut entries = Vec::with_capacity(n * n);
    let mut guards: Vec<_> = nonzero_condition(ctx, determinant)?.into_iter().collect();
    for &entry in &cofactor {
        let (value, conditions) = cancel(ctx, divide(ctx, entry, scale)?)?;
        guards.extend(conditions);
        entries.push(value);
    }
    guarded_entries(ctx, dense, &entries, guards)
}

fn guarded_entries(
    ctx: &Ctx<'_>,
    dense: &Dense,
    entries: &[Expr],
    mut guards: Vec<Expr>,
) -> Result<(Expr, Vec<Expr>), Error> {
    guards.extend(verin_core_functions::generator_guards(
        ctx,
        &dense.entries,
        entries,
    )?);
    Ok((build(ctx, dense.rows, dense.columns, entries)?, guards))
}
