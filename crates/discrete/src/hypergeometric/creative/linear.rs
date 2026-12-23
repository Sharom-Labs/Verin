//! A bounded exact nullspace search in coefficient space. Replay does not
//! call this module; it multiplies the returned polynomials directly.

use std::collections::HashMap;

use verin_kernel::{Ctx, Error, Rational};
use verin_polynomials::{Monomial, MultivariateRationalPolynomial as Poly};

/// A null vector with at least one of the final `required` entries nonzero.
/// Put witness columns first, so their free directions cannot mask a
/// recurrence. Columns are bivariate polynomials required to sum to zero.
pub(super) fn relation(
    ctx: &Ctx<'_>,
    columns: &[Poly],
    required: usize,
) -> Result<Option<Vec<Rational>>, Error> {
    let width = columns.len();
    let mut locations = HashMap::<Monomial, usize>::new();
    let mut rows = Vec::<Vec<Rational>>::new();
    for (j, column) in columns.iter().enumerate() {
        for (monomial, coefficient) in column.terms() {
            let i = *locations.entry(monomial.clone()).or_insert_with(|| {
                rows.push(vec![Rational::ZERO; width]);
                rows.len() - 1
            });
            rows[i][j] = coefficient.clone();
        }
    }
    let run = ctx.run();
    let mut pivots = Vec::new();
    for j in 0..width {
        ctx.check()?;
        let i = pivots.len();
        let Some(pivot) = (i..rows.len()).find(|&k| !rows[k][j].is_zero()) else {
            if j < width - required {
                continue;
            }
            // Columns beyond j are zero in this candidate. Back substitution
            // solves the resulting triangular equations without searching.
            let mut vector = vec![Rational::ZERO; width];
            vector[j] = Rational::ONE;
            for (i, k) in pivots.into_iter().enumerate().rev() {
                let mut s = Rational::ZERO;
                for (a, b) in rows[i][k + 1..=j].iter().zip(&vector[k + 1..=j]) {
                    if !a.is_zero() && !b.is_zero() {
                        s = s.subtract(&a.multiply(b, run)?, run)?;
                    }
                }
                vector[k] = s;
            }
            return Ok(Some(vector));
        };
        rows.swap(i, pivot);
        let inv = rows[i][j].reciprocal()?;
        for v in &mut rows[i][j..] {
            *v = v.multiply(&inv, run)?;
        }
        let (before, after) = rows.split_at_mut(i + 1);
        for row in after {
            let scale = row[j].clone();
            if scale.is_zero() {
                continue;
            }
            row[j] = Rational::ZERO;
            for (v, p) in row[j + 1..].iter_mut().zip(&before[i][j + 1..]) {
                if !p.is_zero() {
                    *v = v.subtract(&scale.multiply(p, run)?, run)?;
                }
            }
        }
        pivots.push(j);
    }
    Ok(None)
}
