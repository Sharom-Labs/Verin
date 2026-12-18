//! Whether two polynomials are coprime over the Gaussian rationals.
//!
//! In one atom, Euclid's algorithm decides it. In several, a common factor
//! `g` that involves atom `x` survives specializing the other atoms at a
//! point where both leading coefficients in `x` stay nonzero (`g`'s
//! leading coefficient divides theirs, so its degree in `x` is kept): so
//! when, for every atom both use, some such specialization has coprime
//! images in `x`, no common factor exists. Atoms other than symbols can be
//! related (`√2` reads as an atom), so nothing is decided over them (R1 in
//! docs/design/checker-extraction.md).

use cedar_kernel::{Ctx, Error, Expr, NodeView};

use super::super::gaussian::Gaussian;
use super::arithmetic::Polynomial;

/// Specializations tried per atom before giving up.
const POINTS: i64 = 6;

/// `Some(true)` when coprime, `Some(false)` when a common factor is
/// certain (one atom), `None` when not decided.
pub(crate) fn coprime(
    ctx: &Ctx<'_>,
    atoms: &[Expr],
    left: &Polynomial,
    right: &Polynomial,
) -> Result<Option<bool>, Error> {
    let nonzero_constant = |p: &Polynomial| p.is_constant() && !p.is_zero();
    if nonzero_constant(left) || nonzero_constant(right) {
        return Ok(Some(true));
    }
    let mut used = left.used_atoms();
    for index in right.used_atoms() {
        if !used.contains(&index) {
            used.push(index);
        }
    }
    for &index in &used {
        if !matches!(ctx.view(atoms[index])?, NodeView::Symbol(_)) {
            return Ok(None);
        }
    }
    if used.len() <= 1 {
        return euclid(ctx, left, right);
    }
    let shared: Vec<usize> = used
        .into_iter()
        .filter(|&k| left.degree_in(k).unwrap_or(0) > 0 && right.degree_in(k).unwrap_or(0) > 0)
        .collect();
    for &k in &shared {
        if !coprime_in(ctx, k, atoms.len(), left, right)? {
            return Ok(None);
        }
    }
    Ok(Some(true))
}

/// Whether some specialization of every atom but `k` keeps both leading
/// coefficients in `k` and leaves coprime images.
fn coprime_in(
    ctx: &Ctx<'_>,
    k: usize,
    width: usize,
    left: &Polynomial,
    right: &Polynomial,
) -> Result<bool, Error> {
    let (lc, rc) = (left.coefficients_in(k), right.coefficients_in(k));
    for attempt in 1..=POINTS {
        // Distinct small integers per atom, varied by attempt.
        let values: Vec<Gaussian> = (0..width)
            .map(|j| Gaussian::from_i64(attempt * 7 + (j as i64) * (j as i64 + attempt) + 2))
            .collect();
        let (Some(a), Some(b)) = (
            specialize(ctx, k, &lc, &values)?,
            specialize(ctx, k, &rc, &values)?,
        ) else {
            continue;
        };
        if euclid(ctx, &a, &b)? == Some(true) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `Σ c_i(values) x_k^i`, or `None` when the leading coefficient vanishes.
fn specialize(
    ctx: &Ctx<'_>,
    k: usize,
    coefficients: &[Polynomial],
    values: &[Gaussian],
) -> Result<Option<Polynomial>, Error> {
    let width = values.len();
    let mut total = Polynomial::constant(width, Gaussian::ZERO);
    for (power, coefficient) in coefficients.iter().enumerate() {
        let value = coefficient.evaluate(values, ctx)?;
        if power + 1 == coefficients.len() && value.is_zero() {
            return Ok(None);
        }
        let term = Polynomial::constant(width, value).shift(k, power as u32);
        total = total.add(&term, ctx)?;
    }
    Ok(Some(total))
}

/// Euclid's algorithm in (at most) one atom: coprime when the last nonzero
/// remainder is constant. `None` past the size limit.
fn euclid(ctx: &Ctx<'_>, left: &Polynomial, right: &Polynomial) -> Result<Option<bool>, Error> {
    let nonzero_constant = |p: &Polynomial| p.is_constant() && !p.is_zero();
    let (mut a, mut b) = (left.clone(), right.clone());
    while !b.is_zero() {
        ctx.check()?;
        let Some((_, remainder)) = b.divide(&a, ctx)? else {
            return Ok(None);
        };
        a = b;
        b = remainder;
    }
    Ok(Some(nonzero_constant(&a)))
}
