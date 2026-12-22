//! Exact RREF from a nonsingular minor found modulo a prime. The prime
//! proposes row and column indices, not the rational rank or pivot profile.

use verin_execution::Run;
use verin_kernel::{Error, Integer, Rational};
use verin_number_theory::Modulus;

use super::{RationalMatrix, Reduction, integer_rows, small_solution};
use crate::exact::{modular::ModularMatrix, multimodular, residual::Columns};

const PROFILE_PRIME: u64 = (1 << 61) - 1;
pub(crate) const MINIMUM_SIZE: usize = 12;

/// Recover the single kernel direction of a matrix already known to have
/// nullity one. A modular pivot minor proves independence; `coordinates`
/// verifies the reconstructed vector against every original integer row.
pub(crate) fn try_simple_kernel(
    matrix: &RationalMatrix,
    run: &Run,
) -> Result<Option<Vec<Rational>>, Error> {
    let n = matrix.columns;
    let integers = integer_rows(matrix, None, run)?;
    let Some(image) = small_solution::Image::new(&integers, matrix.rows, n, n, run)? else {
        return Ok(None);
    };
    if image.pivots.len() + 1 != n {
        return Ok(None);
    }
    let free = (0..n)
        .find(|&j| image.pivots.binary_search(&j).is_err())
        .expect("a rank n-1 image has one free column");
    let Some(columns) = image.coordinates(&[free], run)? else {
        return Ok(None);
    };
    let mut vector = vec![Rational::ZERO; n];
    vector[free] = Rational::ONE;
    for (&pivot, &ratio) in image.pivots.iter().zip(&columns[0]) {
        vector[pivot] = ratio.rational(run)?.negate();
    }
    Ok(Some(vector))
}

/// `None` means the modular pivot profile could not be certified; the
/// caller then eliminates over the rationals.
pub(crate) fn try_reduce(matrix: &RationalMatrix, run: &Run) -> Result<Option<Reduction>, Error> {
    let (rows, columns) = (matrix.rows, matrix.columns);
    let integers = integer_rows(matrix, None, run)?;
    if rows.min(columns) >= small_solution::MIN_SIZE
        && let Some(image) = small_solution::Image::new(&integers, rows, columns, columns, run)?
    {
        let free: Vec<_> = (0..columns)
            .filter(|j| image.pivots.binary_search(j).is_err())
            .collect();
        if let Some(ratios) = image.coordinates(&free, run)?
            && free.iter().zip(&ratios).all(|(&column, values)| {
                image
                    .pivots
                    .iter()
                    .zip(values)
                    .all(|(&pivot, ratio)| pivot <= column || ratio.numerator == 0)
            })
        {
            let mut reduced = RationalMatrix::zeros(rows, columns);
            for (i, &column) in image.pivots.iter().enumerate() {
                reduced.set(i, column, Rational::ONE);
            }
            for (column, values) in free.into_iter().zip(ratios) {
                for (row, ratio) in values.into_iter().enumerate() {
                    reduced.set(row, column, ratio.rational(run)?);
                }
            }
            return Ok(Some(Reduction {
                reduced,
                pivots: image.pivots,
                transform: None,
            }));
        }
    }
    let modulus = Modulus::new(PROFILE_PRIME).expect("a prime is a modulus");
    let image = ModularMatrix::reduce(rows, columns, &integers, &modulus);
    let (row_order, pivots) = image.pivot_profile(&modulus, run)?;
    let rank = pivots.len();
    let free: Vec<_> = (0..columns)
        .filter(|col| pivots.binary_search(col).is_err())
        .collect();
    let width = free.len();
    let mut reduced = RationalMatrix::zeros(rows, columns);
    for (i, &column) in pivots.iter().enumerate() {
        reduced.set(i, column, Rational::ONE);
    }
    if rank == 0 {
        return Ok(integers.iter().all(Integer::is_zero).then_some(Reduction {
            reduced,
            pivots,
            transform: None,
        }));
    }
    if width != 0 {
        let augmented: Vec<_> = row_order[..rank]
            .iter()
            .flat_map(|&row| {
                let entries = &integers[row * columns..(row + 1) * columns];
                pivots
                    .iter()
                    .chain(&free)
                    .map(|&column| entries[column].clone())
            })
            .collect();
        if rank >= small_solution::MIN_SIZE
            && width >= 8
            && let Some(ratios) = small_solution::wide_coordinates(rank, width, &augmented, run)?
            && let Some((numerators, denominator)) = common_scale(&ratios)
            && (Columns {
                entries: &integers,
                width: columns,
                left: &pivots,
                right: &free,
            })
            .verify(0..rows, &numerators, &denominator, run)?
                == Some(true)
            && ratios.chunks_exact(width).enumerate().all(|(i, row)| {
                free.iter()
                    .zip(row)
                    .all(|(&column, ratio)| column >= pivots[i] || ratio.numerator == 0)
            })
        {
            for (i, row) in ratios.chunks_exact(width).enumerate() {
                for (&column, &ratio) in free.iter().zip(row) {
                    reduced.set(i, column, ratio.rational(run)?);
                }
            }
            return Ok(Some(Reduction {
                reduced,
                pivots,
                transform: None,
            }));
        }
        let Some((numerators, determinant)) = multimodular::solve(rank, width, &augmented, run)?
        else {
            return Ok(None);
        };
        // The solved rows already hold by construction. Check all other rows
        // with the common denominator still in place. Thus every free column
        // really is a combination of the independent pivot columns, even
        // if the prime underestimated rank.
        let remaining = &row_order[rank..];
        match (Columns {
            entries: &integers,
            width: columns,
            left: &pivots,
            right: &free,
        })
        .verify(remaining.iter().copied(), &numerators, &determinant, run)?
        {
            Some(false) => return Ok(None),
            Some(true) => (),
            None => {
                for &row in remaining {
                    run.check()?;
                    let entries = &integers[row * columns..(row + 1) * columns];
                    for (j, &column) in free.iter().enumerate() {
                        let mut sum = Integer::ZERO;
                        for (i, &pivot) in pivots.iter().enumerate() {
                            sum = sum.add_owned(
                                entries[pivot].multiply(&numerators[i * width + j], run)?,
                            );
                        }
                        if sum != entries[column].multiply(&determinant, run)? {
                            return Ok(None);
                        }
                    }
                }
            }
        }
        for (i, row) in numerators.chunks_exact(width).enumerate() {
            // A free column before this pivot must have zero at this row:
            // otherwise row equivalence would hold but the result wouldn't
            // be in echelon form (an unlucky prime hid an earlier pivot).
            if free
                .iter()
                .zip(row)
                .any(|(&column, entry)| column < pivots[i] && !entry.is_zero())
            {
                return Ok(None);
            }
            for (column, entry) in free.iter().copied().zip(Rational::with_common_denominator(
                row.to_vec(),
                &determinant,
                run,
            )?) {
                reduced.set(i, column, entry);
            }
        }
    }
    Ok(Some(Reduction {
        reduced,
        pivots,
        transform: None,
    }))
}

fn common_scale(ratios: &[small_solution::Ratio]) -> Option<(Vec<Integer>, Integer)> {
    let scale = ratios.iter().try_fold(1, |scale, r| {
        (scale / small_solution::gcd(scale, r.denominator)).checked_mul(r.denominator)
    })?;
    let numerators = ratios
        .iter()
        .map(|r| Integer::from_i128(i128::from(r.numerator) * i128::from(scale / r.denominator)))
        .collect();
    Some((numerators, Integer::from_i64(scale)))
}
