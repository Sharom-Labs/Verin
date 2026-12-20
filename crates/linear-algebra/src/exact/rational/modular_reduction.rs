//! Exact RREF from a nonsingular minor found modulo a prime. The prime
//! proposes row and column indices, not the rational rank or pivot profile.

use verin_execution::Run;
use verin_kernel::{Error, Integer, Rational};
use verin_number_theory::Modulus;

use super::{RationalMatrix, Reduction, integer_rows};
use crate::exact::{modular::ModularMatrix, multimodular};

const PROFILE_PRIME: u64 = (1 << 61) - 1;
pub(crate) const MINIMUM_SIZE: usize = 12;

/// `None` means the modular pivot profile could not be certified; the
/// caller then eliminates over the rationals.
pub(crate) fn try_reduce(matrix: &RationalMatrix, run: &Run) -> Result<Option<Reduction>, Error> {
    let (rows, columns) = (matrix.rows, matrix.columns);
    let integers = integer_rows(matrix, None, run)?;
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
        let Some((numerators, determinant)) = multimodular::solve(rank, width, &augmented, run)?
        else {
            return Ok(None);
        };
        // The solved rows already hold by construction. Check all other rows
        // with the common denominator still in place. Thus every free column
        // really is a combination of the independent pivot columns, even
        // if the prime underestimated rank.
        for &row in &row_order[rank..] {
            run.check()?;
            let entries = &integers[row * columns..(row + 1) * columns];
            for (j, &column) in free.iter().enumerate() {
                let mut sum = Integer::ZERO;
                for (i, &pivot) in pivots.iter().enumerate() {
                    sum = sum.add_owned(entries[pivot].multiply(&numerators[i * width + j], run)?);
                }
                if sum != entries[column].multiply(&determinant, run)? {
                    return Ok(None);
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
