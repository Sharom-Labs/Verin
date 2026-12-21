//! Recover the characteristic polynomial from word-prime Hessenberg
//! images. Clear denominators by row in the pencil, not by rescaling the
//! whole matrix: `det(x D - D A) = det(D) det(x I - A)`.

use verin_execution::{Run, map_in_order};
use verin_kernel::{Error, Integer, Rational};
use verin_number_theory::{is_prime_u64, remainder_u64};

use super::{RationalMatrix, row_denominator, scale_integer_row};
use crate::exact::{
    berkowitz,
    multimodular::{bound_bits_with, garner::Garner, pencil, word},
};

const MINIMUM_SIZE: usize = 8;
const MAX_PRIMES: u64 = 256;

/// Monic characteristic coefficients in descending order.
pub(crate) fn coefficients(matrix: &RationalMatrix, run: &Run) -> Result<Vec<Rational>, Error> {
    if matrix.rows >= MINIMUM_SIZE
        && let Some(result) = modular(matrix, run)?
    {
        return Ok(result);
    }
    berkowitz::characteristic_polynomial(matrix, run)
}

fn modular(matrix: &RationalMatrix, run: &Run) -> Result<Option<Vec<Rational>>, Error> {
    let n = matrix.rows;
    let mut integers = Vec::with_capacity(matrix.entries.len());
    let mut scales = Vec::with_capacity(n);
    let mut scale_product = Integer::ONE;
    // For |x|=1 the diagonal entry's magnitude is at most |a_ii|+d_i.
    // Add the difference of squares to each row's squared norm, then use
    // Hadamard and Cauchy's coefficient bound on the unit circle.
    let mut bits = 1u64; // Signed reconstruction needs twice the bound.
    for i in 0..n {
        run.check()?;
        let scale = row_denominator(matrix, i, run)?;
        scale_integer_row(matrix, i, &scale, &mut integers, run)?;
        let diagonal = integers[i * n + i].abs();
        let adjustment = diagonal.shift_left(1).add(&scale).multiply(&scale, run)?;
        bits += bound_bits_with(&integers[i * n..(i + 1) * n], adjustment, run)?;
        if bits.div_ceil(30) > MAX_PRIMES {
            return Ok(None);
        }
        scale_product = scale_product.multiply(&scale, run)?;
        scales.push(scale);
    }
    let count = bits.div_ceil(30) as usize;
    let mut primes = Vec::with_capacity(count);
    // Skipping denominator primes lets each image work on A itself. The
    // rows and scale product are reduced from the precomputed integers.
    for p in ((1 << 30)..=i32::MAX as u64).rev().step_by(2) {
        run.check()?;
        if is_prime_u64(p) && remainder_u64(&scale_product, p) != 0 {
            primes.push(p);
            if primes.len() == count {
                break;
            }
        }
    }
    if primes.len() != count {
        return Ok(None);
    }
    let images = map_in_order(run, &primes, |_, &prime| {
        let p = prime as u32;
        let mut image = Vec::with_capacity(integers.len());
        for (row, scale) in integers.chunks_exact(n).zip(&scales) {
            run.check()?;
            let inverse =
                word::Multiplier::new(word::inverse(remainder_u64(scale, prime) as u32, p), p);
            image.extend(
                row.iter()
                    .map(|entry| inverse.apply(remainder_u64(entry, prime) as u32, p)),
            );
        }
        let mut coefficients = pencil::characteristic_image(&mut image, n, p, run)?;
        let multiplier = word::Multiplier::new(remainder_u64(&scale_product, prime) as u32, p);
        for coefficient in &mut coefficients {
            *coefficient = multiplier.apply(*coefficient, p);
        }
        Ok::<_, verin_execution::Interrupt>(coefficients)
    })?;
    let crt = Garner::new(&primes, run)?;
    let numerators = (0..n)
        .rev()
        .map(|j| crt.reconstruct(|i| u64::from(images[i][j]), run))
        .collect::<Result<Vec<_>, _>>()?;
    let mut result = Vec::with_capacity(n + 1);
    result.push(Rational::ONE);
    result.extend(Rational::with_common_denominator(
        numerators,
        &scale_product,
        run,
    )?);
    Ok(Some(result))
}
