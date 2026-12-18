//! `inverse`: Gauss-Jordan over the rationals for numbers-only matrices;
//! otherwise the Cayley-Hamilton adjugate over the determinant, each entry
//! in lowest terms, guarded by `determinant ≠ 0` unless the determinant is
//! a nonzero constant. An exactly singular matrix raises `SingularMatrix`.
//!
//! Each entry's own `cancel` guards are dropped: an entry `p/q` in lowest
//! terms has `q` dividing the determinant, so it is defined wherever the
//! determinant guard holds.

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
    let output = Value::Expr(with_guards(ctx, inverse, &guards)?);
    let matrix = super::expression("inverse", arguments, 0)?;
    crate::certificates::record(ctx, "inverse", arguments, &output, "inverse", || {
        Ok(vec![matrix, inverse])
    })?;
    Ok(output)
}

/// The inverse and the guards it needs.
pub(crate) fn inverse_of(ctx: &Ctx<'_>, dense: &Dense) -> Result<(Expr, Vec<Expr>), Error> {
    if let Some(matrix) = rational_matrix(ctx, dense)? {
        let inverse = exact::rational::inverse(&matrix, ctx.run())?.ok_or_else(singular)?;
        return Ok((from_rational(ctx, &inverse)?, Vec::new()));
    }
    let n = dense.rows;
    if let Some((entries, guards)) = crate::domain::compute::inverse(ctx, dense)? {
        return Ok((build(ctx, n, n, &entries)?, guards));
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
    for &entry in &cofactor {
        let (value, _) = cancel(ctx, divide(ctx, entry, scale)?)?;
        entries.push(value);
    }
    let guards: Vec<Expr> = nonzero_condition(ctx, determinant)?.into_iter().collect();
    Ok((build(ctx, n, n, &entries)?, guards))
}
