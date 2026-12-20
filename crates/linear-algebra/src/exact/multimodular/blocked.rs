//! Dense modular determinant with a panel factorization and delayed modular
//! reduction of the trailing update. All stored residues fit in 30 bits.

use verin_execution::{Interrupt, Run};
use verin_kernel::Integer;
use verin_number_theory::{Modulus, remainder_u64};

use super::word::Multiplier;

pub(super) const PRIME_BITS: u64 = 29;
pub(super) const PRIME_MAXIMUM: u64 = (1 << 30) - 1;
const PANEL: usize = 16;

pub(super) fn determinant(
    size: usize,
    entries: &[Integer],
    prime: u64,
    run: &Run,
) -> Result<u64, Interrupt> {
    run.check()?;
    let mut matrix: Vec<u32> = entries
        .iter()
        .map(|value| remainder_u64(value, prime) as u32)
        .collect();
    let modulus = Modulus::new(prime).expect("a prime is a modulus");
    let p = prime as u32;
    let mut determinant = 1;
    let mut right = vec![[0; PANEL]; size];
    for start in (0..size).step_by(PANEL) {
        let end = (start + PANEL).min(size);
        for column in start..end {
            run.check()?;
            let trailing = &mut matrix[column * size..];
            let Some(offset) = trailing.chunks_exact(size).position(|row| row[column] != 0) else {
                return Ok(0);
            };
            if offset != 0 {
                let (above, below) = trailing.split_at_mut(offset * size);
                // The active panel includes previously computed multipliers.
                above[start..size].swap_with_slice(&mut below[start..size]);
                determinant = modulus.negate(determinant);
            }
            let (source, below) = trailing.split_at_mut(size);
            let pivot = u64::from(source[column]);
            determinant = determinant * pivot % prime;
            let inverse = modulus
                .inverse(pivot)
                .expect("a nonzero pivot modulo a prime");
            let inverse = Multiplier::new(inverse as u32, p);
            for row in below.chunks_exact_mut(size) {
                if row[column] != 0 {
                    let factor = inverse.apply(row[column], p);
                    row[column] = factor;
                    let multiple = Multiplier::new(factor, p);
                    for (entry, &value) in row[column + 1..end]
                        .iter_mut()
                        .zip(&source[column + 1..end])
                    {
                        *entry = subtract(*entry, multiple.apply(value, p), p);
                    }
                }
            }
        }
        if end != size {
            update_trailing(&mut matrix, &mut right, size, start, end, prime);
        }
    }
    Ok(determinant)
}

fn update_trailing(
    matrix: &mut [u32],
    right: &mut [[u32; PANEL]],
    size: usize,
    start: usize,
    end: usize,
    prime: u64,
) {
    // Solve L11 U12 = A12 first, storing U12 transposed so the rank-PANEL
    // trailing update can read both operands of each dot product contiguously.
    let right = &mut right[..size - end];
    for (column, column_values) in (end..size).zip(&mut *right) {
        for (i, row) in matrix[start * size..end * size]
            .chunks_exact(size)
            .enumerate()
        {
            let dot = dot(&row[start..start + i], &column_values[..i]);
            column_values[i] = subtract(row[column], (dot % prime) as u32, prime as u32);
        }
    }
    for row in matrix[end * size..].chunks_exact_mut(size) {
        let (left, output) = row.split_at_mut(end);
        let factors: &[u32; PANEL] = left[start..end].try_into().expect("full leading panel");
        for (entry, column) in output.iter_mut().zip(&*right) {
            // The fixed-size dot product lets the compiler unroll its loads
            // and issue wide multiplies, with one reduction per output.
            let mut sum = 0;
            for k in 0..PANEL {
                sum += u64::from(factors[k]) * u64::from(column[k]);
            }
            *entry = subtract(*entry, (sum % prime) as u32, prime as u32);
        }
    }
}

#[inline]
fn dot(left: &[u32], right: &[u32]) -> u64 {
    // At most 16 products, each < 2^60, so even the unreduced sum fits.
    left.iter()
        .zip(right)
        .map(|(&a, &b)| u64::from(a) * u64::from(b))
        .sum()
}

#[inline]
fn subtract(a: u32, b: u32, prime: u32) -> u32 {
    if a >= b { a - b } else { a + prime - b }
}
