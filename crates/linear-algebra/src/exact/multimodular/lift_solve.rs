//! Dixon lifting for a narrow solve on small integer entries. One inverse
//! over the base field supplies all the digits of every right-hand side.
//! The exact determinant turns the lifted solution into integer Cramer
//! numerators, so ordinary signed reconstruction suffices.

use verin_execution::{Run, map_in_order};
use verin_kernel::{Error, Integer};

use super::{determinant, word};

const PRIME: u32 = 134_217_689; // largest prime below 2^27

pub(super) fn solve(
    n: usize,
    width: usize,
    input: &[Integer],
    run: &Run,
) -> Result<Option<(Vec<Integer>, Integer)>, Error> {
    if !(64..=256).contains(&n) || width < 2 {
        return Ok(None);
    }
    let cols = n + width;
    let mut left = Vec::with_capacity(n * n);
    let mut rhs = vec![0_i64; n * width];
    let mut bits = 1;
    for (i, row) in input.chunks_exact(cols).enumerate() {
        run.check()?;
        let Some(row) = row
            .iter()
            .map(|entry| {
                let x = i32::try_from(entry.to_i64()?).ok()?;
                (x.unsigned_abs() < 1 << 25).then_some(x)
            })
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(None);
        };
        left.extend_from_slice(&row[..n]);
        let square = |a: i32| u64::from(a.unsigned_abs()).pow(2);
        let squares = row[..n].iter().copied().map(square).sum::<u64>()
            + row[n..]
                .iter()
                .copied()
                .map(square)
                .max()
                .expect("nonempty RHS");
        bits += (u64::BITS - squares.leading_zeros()).div_ceil(2);
        for (j, &entry) in row[n..].iter().enumerate() {
            rhs[j * n + i] = i64::from(entry);
        }
    }
    // Hadamard bounds the determinant of each one-column replacement.
    // The lifting modulus exceeds 2^bits so signed Cramer numerators
    // are unique. Accumulate two base-p digits per word to halve the
    // arbitrary-precision updates.
    let blocks = bits.div_ceil(52) as usize;
    let p = i64::from(PRIME);
    let mut image: Vec<_> = left
        .iter()
        .map(|&a| i64::from(a).rem_euclid(p) as u32)
        .collect();
    let mut inverse = vec![0; n * n];
    for i in 0..n {
        inverse[i * n + i] = 1;
    }
    if word::solve(&mut image, &mut inverse, n, PRIME, run)?.is_none() {
        return Ok(None);
    }
    drop(image);
    let exact: Vec<_> = left
        .iter()
        .map(|&a| Integer::from_i64(i64::from(a)))
        .collect();
    let det = determinant(n, &exact, run)?;
    drop(exact);
    let block_base = Integer::from_u64(u64::from(PRIME).pow(2));
    let mut powers = Vec::with_capacity(blocks);
    let mut modulus = Integer::ONE;
    for _ in 0..blocks {
        powers.push(modulus.clone());
        modulus = modulus.multiply(&block_base, run)?;
    }
    let half = modulus.shift_right_toward_zero(1);
    let right: Vec<_> = rhs.chunks_exact(n).collect();
    let columns = map_in_order(run, &right, |_, &rhs| -> Result<Vec<Integer>, Error> {
        let lifted = lift_column(&left, &inverse, rhs.to_vec(), &powers, run)?;
        lifted
            .into_iter()
            .map(|residue| {
                let (_, residue) = residue.multiply(&det, run)?.divide_floor(&modulus, run)?;
                Ok(if residue > half {
                    residue.subtract(&modulus)
                } else {
                    residue
                })
            })
            .collect()
    })?;
    let mut numerators = vec![Integer::ZERO; n * width];
    for (j, column) in columns.into_iter().enumerate() {
        for (i, value) in column.into_iter().enumerate() {
            numerators[i * width + j] = value;
        }
    }
    Ok(Some((numerators, det)))
}

fn lift_column(
    left: &[i32],
    inverse: &[u32],
    mut rhs: Vec<i64>,
    powers: &[Integer],
    run: &Run,
) -> Result<Vec<Integer>, Error> {
    let p = i64::from(PRIME);
    let n = rhs.len();
    let mut lifted = vec![Integer::ZERO; n];
    let mut rhs_mod = vec![0; n];
    let mut digit = vec![0; n];
    let mut lower = vec![0; n];
    for (i, power) in powers.iter().enumerate() {
        run.check()?;
        for high_digit in [false, true] {
            for (x, &b) in rhs_mod.iter_mut().zip(&rhs) {
                *x = b.rem_euclid(p) as u32;
            }
            // Each whole modular dot fits in a word: n <= 256 and p < 2^27.
            for (d, row) in digit.iter_mut().zip(inverse.chunks_exact(n)) {
                let dot = row
                    .iter()
                    .zip(&rhs_mod)
                    .map(|(&a, &b)| u64::from(a) * u64::from(b))
                    .sum::<u64>();
                *d = (dot % u64::from(PRIME)) as u32;
            }
            if !high_digit || i + 1 != powers.len() {
                // A z = b (mod p), so (b - A z)/p is the next exact RHS.
                // Its magnitude never exceeds max(initial |b|, max row L1).
                // Even the undivided residual fits in i64 (25 + 8 + 27 bits).
                for (b, row) in rhs.iter_mut().zip(left.chunks_exact(n)) {
                    let dot = row
                        .iter()
                        .zip(&digit)
                        .map(|(&a, &d)| i64::from(a) * i64::from(d))
                        .sum::<i64>();
                    debug_assert_eq!((*b - dot) % p, 0);
                    *b = (*b - dot) / p;
                }
            }
            if !high_digit {
                lower.copy_from_slice(&digit);
            }
        }
        for ((x, &lo), &hi) in lifted.iter_mut().zip(&lower).zip(&digit) {
            let block = u64::from(lo) + u64::from(PRIME) * u64::from(hi);
            *x = x.add(&power.multiply(&Integer::from_u64(block), run)?);
        }
    }
    Ok(lifted)
}
