//! For a few right-hand sides, use one forward elimination per prime for
//! both the determinant and the Cramer numerators. Back substitution only
//! updates the right block, not the left. An invertible image certifies that
//! the integer matrix is nonsingular; otherwise let the general path decide.

use verin_execution::{Interrupt, Run, map_in_order};
use verin_kernel::{Error, Integer};
use verin_number_theory::{is_prime_u64, remainder_u64};

use super::{
    bound_bits_with,
    word::{Multiplier, inverse, multiply, subtract},
};

const FIRST: u64 = i32::MAX as u64;
const PRIME_BITS: u64 = 30;

pub(super) fn solve(
    n: usize,
    width: usize,
    augmented: &[Integer],
    run: &Run,
) -> Result<Option<(Vec<Integer>, Integer)>, Error> {
    let Some(first_image) = image(n, width, augmented, FIRST, run)? else {
        return Ok(None);
    };
    let mut bits = 1u64;
    for row in augmented.chunks_exact(n + width) {
        run.check()?;
        // A Cramer minor brings in *one* right column. Including the
        // largest possible squared RHS entry bounds every such minor.
        let max = row[n..]
            .iter()
            .map(Integer::abs)
            .max()
            .expect("nonempty RHS");
        bits += bound_bits_with(&row[..n], max.multiply(&max, run)?, run)?;
    }
    let count = bits.div_ceil(PRIME_BITS).max(1) as usize;
    let mut more = Vec::with_capacity(count - 1);
    for prime in ((1 << PRIME_BITS)..=FIRST - 2).rev().step_by(2) {
        if more.len() + 1 == count {
            break;
        }
        run.check()?;
        if is_prime_u64(prime) {
            more.push(prime);
        }
    }
    if more.len() + 1 != count {
        return Ok(None);
    }
    let mut primes = vec![FIRST];
    let mut images = vec![first_image];
    let others = map_in_order(run, &more, |_, &p| image(n, width, augmented, p, run))?;
    for (p, image) in more.into_iter().zip(others) {
        if let Some(image) = image {
            primes.push(p);
            images.push(image);
        } else {
            // The common case never needs retries. Keep the existing
            // general solver for inputs whose determinants hit these primes.
            return Ok(None);
        }
    }
    let mut numerators = super::solve::reconstruct(n * width + 1, &primes, &images, run)?;
    let determinant = numerators.pop().expect("last residue is the determinant");
    Ok(Some((numerators, determinant)))
}

fn image(
    n: usize,
    width: usize,
    input: &[Integer],
    prime: u64,
    run: &Run,
) -> Result<Option<Vec<u64>>, Interrupt> {
    let p = prime as u32;
    let columns = n + width;
    let mut entries: Vec<_> = input
        .iter()
        .map(|e| remainder_u64(e, prime) as u32)
        .collect();
    let mut determinant = 1;
    for k in 0..n {
        run.check()?;
        let rows = &mut entries[k * columns..];
        let Some(i) = rows.chunks_exact(columns).position(|r| r[k] != 0) else {
            return Ok(None);
        };
        if i != 0 {
            let (above, below) = rows.split_at_mut(i * columns);
            above[k..columns].swap_with_slice(&mut below[k..columns]);
            determinant = subtract(0, determinant, p);
        }
        let (pivot, below) = rows.split_at_mut(columns);
        determinant = multiply(determinant, pivot[k], p);
        let reciprocal = Multiplier::new(inverse(pivot[k], p), p);
        for entry in &mut pivot[k + 1..] {
            *entry = reciprocal.apply(*entry, p);
        }
        for row in below.chunks_exact_mut(columns) {
            let factor = row[k];
            if factor != 0 {
                subtract_scaled(&mut row[k + 1..], &pivot[k + 1..], factor, p);
            }
        }
    }
    let mut result = vec![0; n * width + 1];
    let scale = Multiplier::new(determinant, p);
    for (out, row) in result
        .chunks_exact_mut(width)
        .zip(entries.chunks_exact(columns))
    {
        for (entry, &value) in out.iter_mut().zip(&row[n..]) {
            *entry = scale.apply(value, p);
        }
    }
    // Triangular substitution on the scaled right-hand side.
    for k in (0..n).rev() {
        run.check()?;
        let (above, solved) = result.split_at_mut(k * width);
        for (i, row) in above.chunks_exact_mut(width).enumerate() {
            let factor = entries[i * columns + k];
            if factor != 0 {
                subtract_scaled(row, &solved[..width], factor, p);
            }
        }
    }
    result[n * width] = determinant;
    Ok(Some(result.into_iter().map(u64::from).collect()))
}

fn subtract_scaled(row: &mut [u32], pivot: &[u32], factor: u32, p: u32) {
    let scale = Multiplier::new(factor, p);
    for (a, &b) in row.iter_mut().zip(pivot) {
        *a = subtract(*a, scale.apply(b, p), p);
    }
}
