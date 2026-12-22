//! Exact polynomial-matrix solve over Q(x), after clearing row denominators.
//! At a field point where A is invertible, one elimination gives det(A)
//! and det(A) A^-1 B. Cramer's rule identifies all these outputs as minors
//! of [A | B]. Their degrees and coefficient bounds therefore apply before
//! division, and one interpolation and CRT lift recovers them exactly.

use verin_execution::{Interrupt, Run, map_in_order};
use verin_kernel::Error;

use super::interpolate_determinant::Evaluation;
use super::interpolate_inverse::{interpolate, lift_images};
use super::polynomial::Polynomial;
use crate::exact::multimodular::word;

/// Row-major numerators, then the (signed) determinant. A singular modular
/// image is not evidence of singularity over Q(x); fall back if a prime
/// cannot provide a complete image.
pub(super) fn solve(
    n: usize,
    width: usize,
    degree: usize,
    entries: &[Polynomial],
    run: &Run,
) -> Result<Option<(Vec<Polynomial>, Polynomial)>, Error> {
    let cells = n * width + 1;
    // Evaluation's Hadamard bound uses all entries in each row, so it also
    // bounds a determinant with any column replaced by one of the RHSs.
    let evaluation = Evaluation::new(n + width, entries, run)?;
    if evaluation.prime_count == 0
        || cells
            .saturating_mul(degree + 1)
            .saturating_mul(evaluation.prime_count)
            > 8 * 1024 * 1024
    {
        return Ok(None);
    }
    let Some(primes) = evaluation.primes(|_| true, run)? else {
        return Ok(None);
    };
    let Some(images) = map_in_order(run, &primes, |_, &p| {
        image(n, width, degree, p as u32, &evaluation, run)
    })?
    .into_iter()
    .collect::<Option<Vec<_>>>() else {
        return Ok(None);
    };
    let mut polynomials = lift_images(&primes, &images, cells, degree, run)?;
    let determinant = polynomials.pop().expect("determinant column");
    Ok(Some((polynomials, determinant)))
}

fn image(
    n: usize,
    width: usize,
    degree: usize,
    p: u32,
    evaluation: &Evaluation,
    run: &Run,
) -> Result<Option<Vec<u32>>, Interrupt> {
    let mut field = evaluation.reduce(p);
    let cells = n * width + 1;
    let mut points = Vec::with_capacity(degree + 1);
    let mut values = Vec::with_capacity((degree + 1) * cells);
    let mut matrix = vec![0; n * (n + width)];
    let mut left = vec![0; n * n];
    let mut right = vec![0; n * width];
    // Unless the determinant is identically zero in this image, at most
    // degree of these points are roots. Skip them without adding a guard.
    for point in 0..=2 * degree as u32 {
        field.at(point, &mut matrix);
        for (row, (a, b)) in matrix
            .chunks_exact(n + width)
            .zip(left.chunks_exact_mut(n).zip(right.chunks_exact_mut(width)))
        {
            a.copy_from_slice(&row[..n]);
            b.copy_from_slice(&row[n..]);
        }
        let Some(determinant) = word::solve_columns(&mut left, &mut right, n, width, p, run)?
        else {
            // If even all remaining points would be too few, give up now.
            if points.len() + (2 * degree - point as usize) < degree + 1 {
                return Ok(None);
            }
            continue;
        };
        let scale = word::Multiplier::new(determinant, p);
        values.extend(right.iter().map(|&value| scale.apply(value, p)));
        values.push(determinant);
        points.push(point);
        if points.len() == degree + 1 {
            return interpolate(&points, &values, cells, p, run).map(Some);
        }
    }
    Ok(None)
}
