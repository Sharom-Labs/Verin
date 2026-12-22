//! Exact inverse numerator matrix over ℚ[x]. Reuse the evaluated integer
//! matrix and the determinant's coefficient bound for its adjugate.

use verin_execution::{Interrupt, Run, map_in_order};
use verin_kernel::Error;
use verin_number_theory::remainder_u64;

use super::interpolate_determinant::Evaluation;
use super::{Gaussian, Wide, polynomial::Polynomial};
use crate::exact::multimodular::{crt::BatchCrt, word};

/// Adjugate (row-major) and determinant. An empty adjugate is returned
/// for a singular matrix; `None` elects the fraction-free fallback.
pub(super) fn adjugate(
    n: usize,
    degree: usize,
    entries: &[Polynomial],
    run: &Run,
) -> Result<Option<(Vec<Polynomial>, Polynomial)>, Error> {
    let evaluation = Evaluation::new(n, entries, run)?;
    let cells = entries.len();
    if cells
        .saturating_mul(degree + 1)
        .saturating_mul(evaluation.prime_count)
        > 8 * 1024 * 1024
    {
        return Ok(None);
    }
    let Some(determinant) = evaluation.determinant(degree, run)? else {
        return Ok(None);
    };
    let Some((_, coefficient)) = determinant.terms.first() else {
        return Ok(Some((Vec::new(), determinant)));
    };
    // Keep only primes for which this coefficient is nonzero. In each
    // image at most `degree` distinct points are then singular.
    let coefficient = coefficient.re.to_integer();
    let Some(primes) = evaluation.primes(|p| remainder_u64(&coefficient, p) != 0, run)? else {
        return Ok(None);
    };
    let Some(images) = map_in_order(run, &primes, |_, &p| {
        image(n, degree, p as u32, &evaluation, run)
    })?
    .into_iter()
    .collect::<Option<Vec<_>>>() else {
        return Ok(None);
    };
    // Hadamard bounds each (n−1)-row minor by the product of those row
    // bounds; the full product still bounds them (all row norms ≥ 1).
    let entries = lift_images(&primes, &images, cells, degree, run)?;
    Ok(Some((entries, determinant)))
}

/// Lift all coefficients of the polynomial outputs together.
pub(super) fn lift_images(
    primes: &[u64],
    images: &[Vec<u32>],
    cells: usize,
    degree: usize,
    run: &Run,
) -> Result<Vec<Polynomial>, Error> {
    let crt = BatchCrt::new(primes, run)?;
    let chunks: Vec<_> = (0..cells).step_by(16).collect();
    Ok(
        map_in_order(run, &chunks, |_, &start| -> Result<Vec<_>, Error> {
            let mut entries = Vec::new();
            for cell in start..(start + 16).min(cells) {
                let mut terms = Vec::with_capacity(degree + 1);
                // Domain polynomials keep the leading term first.
                for power in (0..=degree).rev() {
                    let coefficient = crt
                        .reconstruct(|prime| u64::from(images[prime][power * cells + cell]), run)?;
                    if !coefficient.is_zero() {
                        terms.push((
                            power as u64,
                            Gaussian {
                                re: Wide::from_integer(&coefficient),
                                im: Wide::ZERO,
                            },
                        ));
                    }
                }
                entries.push(Polynomial { terms });
            }
            Ok(entries)
        })?
        .into_iter()
        .flatten()
        .collect(),
    )
}

fn image(
    n: usize,
    degree: usize,
    p: u32,
    evaluation: &Evaluation,
    run: &Run,
) -> Result<Option<Vec<u32>>, Interrupt> {
    let mut field = evaluation.reduce(p);
    let cells = n * n;
    let points_needed = degree + 1;
    let mut points = Vec::with_capacity(points_needed);
    let mut values = Vec::with_capacity(points_needed * cells);
    let mut left = vec![0; cells];
    let mut right = vec![0; cells];
    let mut columns = vec![0; n];
    for point in 0..=2 * degree as u32 {
        field.at(point, &mut left);
        if word::adjugate(&mut left, &mut right, &mut columns, p, run)? {
            points.push(point);
            values.extend_from_slice(&right);
            if points.len() == points_needed {
                break;
            }
        }
    }
    if points.len() != points_needed {
        return Ok(None);
    }
    Ok(Some(interpolate(&points, &values, cells, p, run)?))
}

/// Lagrange interpolation weights, shared by all entries. If P(x) is
/// the monic product of (x − point) for every sampled point, the j-th
/// basis polynomial is P(x) / ((x − point_j) · P'(point_j)). Construct
/// the numerator by synthetic division and get P' by evaluation.
pub(super) fn interpolate(
    points: &[u32],
    values: &[u32],
    cells: usize,
    p: u32,
    run: &Run,
) -> Result<Vec<u32>, Interrupt> {
    let count = points.len();
    let mut product = Vec::with_capacity(count + 1);
    product.push(1);
    for &point in points {
        let neg = word::Multiplier::new(word::subtract(0, point, p), p);
        product.push(1);
        for j in (1..product.len() - 1).rev() {
            product[j] = word::add(product[j - 1], neg.apply(product[j], p), p);
        }
        product[0] = neg.apply(product[0], p);
    }
    let mut quotient = vec![1; count];
    let mut result = vec![0; values.len()];
    for (&point, sample) in points.iter().zip(values.chunks_exact(cells)) {
        run.check()?;
        let x = word::Multiplier::new(point, p);
        for j in (0..count - 1).rev() {
            quotient[j] = word::add(product[j + 1], x.apply(quotient[j + 1], p), p);
        }
        let derivative = quotient
            .iter()
            .rev()
            .fold(0, |sum, &q| word::add(x.apply(sum, p), q, p));
        let scale = word::Multiplier::new(word::inverse(derivative, p), p);
        for (output, &q) in result.chunks_exact_mut(cells).zip(&quotient) {
            let weight = word::Multiplier::new(scale.apply(q, p), p);
            for (output, &value) in output.iter_mut().zip(sample) {
                *output = word::add(*output, weight.apply(value, p), p);
            }
        }
    }
    Ok(result)
}
