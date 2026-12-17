//! Matrix powers over the entry domain: `M = N / d` with `N` over the
//! Gaussian integers, so `M^k = N^k / d^k`, with `N^k` by repeated squaring
//! (binary powering) and every entry written back expanded once.

use cedar_kernel::{Ctx, Error, Expr, Integer};

use super::polynomial::{Arithmetic, Polynomial};
use super::{Reach, read_matrix};
use crate::matrix::Dense;

/// The entries of `dense^exponent` (square, `exponent ≥ 2`), expanded, or
/// `None` outside the domain.
pub(crate) fn power(
    ctx: &Ctx<'_>,
    dense: &Dense,
    exponent: u64,
) -> Result<Option<Vec<Expr>>, Error> {
    let n = dense.rows;
    let Some(read) = read_matrix(ctx, n, n, &dense.entries, Reach::Power(exponent))? else {
        return Ok(None);
    };
    let (mut domain, entries, denominator) = read.whole(ctx)?;
    let arithmetic = &mut domain.arithmetic;
    let result = match super::modular_power::power(
        &arithmetic.layout,
        n,
        &entries,
        exponent,
        arithmetic.run,
    )? {
        Some(result) => result,
        None => binary_power(arithmetic, n, entries, exponent)?,
    };
    let scale = power_of_integer(ctx, &denominator, exponent)?;
    let mut written = Vec::with_capacity(n * n);
    for entry in &result {
        written.push(domain.expression(ctx, entry, &scale)?);
    }
    Ok(Some(written))
}

/// `base^exponent` for a square matrix (`exponent ≥ 1`).
fn binary_power(
    arithmetic: &mut Arithmetic<'_>,
    n: usize,
    base: Vec<Polynomial>,
    exponent: u64,
) -> Result<Vec<Polynomial>, Error> {
    let mut square = base;
    let mut result: Option<Vec<Polynomial>> = None;
    let mut remaining = exponent;
    loop {
        if remaining & 1 == 1 {
            result = Some(match result {
                None => square.clone(),
                Some(current) => product(arithmetic, n, &current, &square)?,
            });
        }
        remaining >>= 1;
        if remaining == 0 {
            break;
        }
        square = product(arithmetic, n, &square, &square)?;
    }
    Ok(result.unwrap_or(square))
}

/// `left · right` for square matrices of size `n`.
pub(crate) fn product(
    arithmetic: &mut Arithmetic<'_>,
    n: usize,
    left: &[Polynomial],
    right: &[Polynomial],
) -> Result<Vec<Polynomial>, Error> {
    let mut result = Vec::with_capacity(n * n);
    for row in 0..n {
        arithmetic.run.check()?;
        let row_entries: Vec<&Polynomial> = left[row * n..(row + 1) * n].iter().collect();
        for column in 0..n {
            let column_entries: Vec<&Polynomial> =
                (0..n).map(|index| &right[index * n + column]).collect();
            result.push(arithmetic.dot(&row_entries, &column_entries)?);
        }
    }
    Ok(result)
}

/// `base^exponent` by repeated squaring.
fn power_of_integer(ctx: &Ctx<'_>, base: &Integer, exponent: u64) -> Result<Integer, Error> {
    let run = ctx.run();
    let (mut result, mut square, mut remaining) = (Integer::ONE, base.clone(), exponent);
    while remaining > 0 {
        if remaining & 1 == 1 {
            result = result.multiply(&square, run)?;
        }
        remaining >>= 1;
        if remaining > 0 {
            square = square.multiply(&square, run)?;
        }
    }
    Ok(result)
}
