//! Berkowitz's characteristic polynomial on expression entries (the same
//! steps as `exact::berkowitz`, every product expanded), and the
//! Cayley-Hamilton adjugate built from it.

use cedar_kernel::{Ctx, Error, Expr};

use super::{dot, expand, integer, negate, sum};

/// The coefficients of `det(x·I − M)`, leading first, each expanded.
pub(crate) fn characteristic_coefficients(
    ctx: &Ctx<'_>,
    size: usize,
    entries: &[Expr],
) -> Result<Vec<Expr>, Error> {
    let at = |row: usize, column: usize| entries[row * size + column];
    let mut coefficients = vec![integer(ctx, 1)?];
    for step in 0..size {
        ctx.check()?;
        let start = size - 1 - step;
        let inner = size - start - 1;
        let mut column = vec![integer(ctx, 1)?, negate(ctx, at(start, start))?];
        let mut vector: Vec<Expr> = (start + 1..size).map(|row| at(row, start)).collect();
        for power in 0..inner {
            let mut terms = Vec::with_capacity(inner);
            for (index, &value) in vector.iter().enumerate() {
                terms.push(ctx.multiply(at(start, start + 1 + index), value)?);
            }
            column.push(expand(ctx, negate(ctx, sum(ctx, &terms)?)?)?);
            if power + 1 < inner {
                let mut next = Vec::with_capacity(inner);
                for row in 0..inner {
                    let mut terms = Vec::with_capacity(inner);
                    for (index, &value) in vector.iter().enumerate() {
                        terms.push(ctx.multiply(at(start + 1 + row, start + 1 + index), value)?);
                    }
                    next.push(expand(ctx, sum(ctx, &terms)?)?);
                }
                vector = next;
            }
        }
        let mut next = Vec::with_capacity(column.len());
        for row in 0..column.len() {
            let mut terms = Vec::new();
            for (index, &coefficient) in coefficients.iter().enumerate() {
                if index <= row {
                    terms.push(ctx.multiply(column[row - index], coefficient)?);
                }
            }
            next.push(expand(ctx, sum(ctx, &terms)?)?);
        }
        coefficients = next;
    }
    Ok(coefficients)
}

/// `det(M) = (−1)^n · c_n`.
pub(crate) fn determinant_from(
    ctx: &Ctx<'_>,
    size: usize,
    coefficients: &[Expr],
) -> Result<Expr, Error> {
    let last = coefficients[size];
    if size.is_multiple_of(2) {
        Ok(last)
    } else {
        expand(ctx, negate(ctx, last)?)
    }
}

/// `B = M^(n−1) + c_1·M^(n−2) + ... + c_(n−1)·I`, so that
/// `M · B = −c_n · I` (Cayley-Hamilton): the adjugate is `(−1)^(n−1)·B`.
pub(crate) fn cayley_hamilton_cofactor(
    ctx: &Ctx<'_>,
    size: usize,
    entries: &[Expr],
    coefficients: &[Expr],
) -> Result<Vec<Expr>, Error> {
    let zero = integer(ctx, 0)?;
    let mut current = vec![zero; size * size];
    for index in 0..size {
        current[index * size + index] = integer(ctx, 1)?;
    }
    for &coefficient in coefficients.iter().take(size).skip(1) {
        ctx.check()?;
        let mut next = Vec::with_capacity(size * size);
        for row in 0..size {
            for column in 0..size {
                let mut value = dot(ctx, entries, size, row, &current, size, column)?;
                if row == column {
                    value = expand(ctx, ctx.add(value, coefficient)?)?;
                }
                next.push(value);
            }
        }
        current = next;
    }
    Ok(current)
}
