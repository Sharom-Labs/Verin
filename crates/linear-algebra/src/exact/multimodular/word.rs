//! Dense determinant over a prime below 2³¹. A row update uses one fixed
//! multiplier, so its scaled reciprocal can be computed outside the loop.

use verin_execution::{Interrupt, Run};
use verin_number_theory::Modulus;

#[derive(Clone, Copy)]
pub(crate) struct Multiplier {
    factor: u32,
    reciprocal: u64,
}

impl Multiplier {
    pub(crate) fn new(factor: u32, p: u32) -> Self {
        Self {
            factor,
            reciprocal: (u64::from(factor) << 32) / u64::from(p),
        }
    }

    #[inline]
    pub(crate) fn apply(self, value: u32, p: u32) -> u32 {
        // Shoup's bound: the approximate quotient is exact or one too
        // small; the nonnegative difference fits in a word (< 2p).
        let q = ((u64::from(value) * self.reciprocal) >> 32) as u32;
        let residue = value
            .wrapping_mul(self.factor)
            .wrapping_sub(q.wrapping_mul(p));
        if residue >= p { residue - p } else { residue }
    }
}

#[inline]
pub(crate) fn add(a: u32, b: u32, p: u32) -> u32 {
    let sum = a + b;
    if sum >= p { sum - p } else { sum }
}

#[inline]
pub(crate) fn subtract(a: u32, b: u32, p: u32) -> u32 {
    add(a, p - b, p)
}

pub(crate) fn multiply(a: u32, b: u32, p: u32) -> u32 {
    ((u64::from(a) * u64::from(b)) % u64::from(p)) as u32
}

pub(crate) fn inverse(value: u32, p: u32) -> u32 {
    Modulus::new(u64::from(p))
        .and_then(|m| m.inverse(u64::from(value)))
        .expect("nonzero residue modulo a prime") as u32
}

pub(crate) fn determinant(
    matrix: &mut [u32],
    n: usize,
    p: u32,
    run: &Run,
) -> Result<u32, Interrupt> {
    debug_assert_eq!(matrix.len(), n * n);
    let mut determinant = 1;
    let mut odd = false;
    for col in 0..n {
        run.check()?;
        let tail = &mut matrix[col * n..];
        let Some(pivot) = tail.chunks_exact(n).position(|row| row[col] != 0) else {
            return Ok(0);
        };
        if pivot != 0 {
            let (above, below) = tail.split_at_mut(pivot * n);
            above[col..n].swap_with_slice(&mut below[col..n]);
            odd = !odd;
        }
        let (source, rest) = tail.split_at_mut(n);
        let leading = source[col];
        determinant = multiply(determinant, leading, p);
        if rest.is_empty() {
            break;
        }
        let inv = Multiplier::new(inverse(leading, p), p);
        for row in rest.chunks_exact_mut(n) {
            if row[col] == 0 {
                continue;
            }
            let factor = Multiplier::new(inv.apply(row[col], p), p);
            for (a, &b) in row[col + 1..].iter_mut().zip(&source[col + 1..]) {
                *a = subtract(*a, factor.apply(b, p), p);
            }
        }
    }
    Ok(if odd { p - determinant } else { determinant })
}

/// Overwrites `right` with the adjugate if the image is invertible. A
/// singular specialized matrix is not evidence of a zero determinant
/// polynomial; the caller can sample at another point.
pub(crate) fn adjugate(
    left: &mut [u32],
    right: &mut [u32],
    n: usize,
    p: u32,
    run: &Run,
) -> Result<bool, Interrupt> {
    right.fill(0);
    for row in 0..n {
        right[row * n + row] = 1;
    }
    let Some(determinant) = solve(left, right, n, p, run)? else {
        return Ok(false);
    };
    let scale = Multiplier::new(determinant, p);
    for value in right {
        *value = scale.apply(*value, p);
    }
    Ok(true)
}

/// Replace the right block by `left⁻¹ · right` and return `det(left)`.
pub(super) fn solve(
    left: &mut [u32],
    right: &mut [u32],
    n: usize,
    p: u32,
    run: &Run,
) -> Result<Option<u32>, Interrupt> {
    let mut determinant = 1;
    for col in 0..n {
        run.check()?;
        let Some(pivot_row) = (col..n).find(|&row| left[row * n + col] != 0) else {
            return Ok(None);
        };
        let at = col * n;
        let from = pivot_row * n;
        if pivot_row != col {
            for k in col..n {
                left.swap(at + k, from + k);
            }
            for k in 0..n {
                right.swap(at + k, from + k);
            }
            determinant = subtract(0, determinant, p);
        }
        let pivot = left[at + col];
        determinant = multiply(determinant, pivot, p);
        let reciprocal = Multiplier::new(inverse(pivot, p), p);
        for value in &mut left[at + col + 1..at + n] {
            *value = reciprocal.apply(*value, p);
        }
        for value in &mut right[at..at + n] {
            *value = reciprocal.apply(*value, p);
        }
        let (above_left, left) = left.split_at_mut(at);
        let (pivot_left, below_left) = left.split_at_mut(n);
        let (above_right, right) = right.split_at_mut(at);
        let (pivot_right, below_right) = right.split_at_mut(n);
        let left_rows = above_left
            .chunks_exact_mut(n)
            .chain(below_left.chunks_exact_mut(n));
        let right_rows = above_right
            .chunks_exact_mut(n)
            .chain(below_right.chunks_exact_mut(n));
        for (l, r) in left_rows.zip(right_rows) {
            let factor = l[col];
            if factor != 0 {
                let multiple = Multiplier::new(factor, p);
                for (a, &b) in l[col + 1..].iter_mut().zip(&pivot_left[col + 1..]) {
                    *a = subtract(*a, multiple.apply(b, p), p);
                }
                for (a, &b) in r.iter_mut().zip(&*pivot_right) {
                    *a = subtract(*a, multiple.apply(b, p), p);
                }
            }
        }
    }
    Ok(Some(determinant))
}
