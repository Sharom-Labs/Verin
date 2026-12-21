//! Determinant of `A + x B` over a word-sized prime field. If `B` is
//! nonsingular, one matrix solve and one characteristic polynomial replace
//! the `n + 1` eliminations of evaluation and interpolation.

use verin_execution::{Interrupt, Run};

use super::word::{self, Multiplier, add, inverse, multiply, subtract};

/// Coefficients in increasing degree, or `None` if this image of `B` is
/// singular. The caller may interpolate `det(A + x B)` for that prime.
pub(crate) fn determinant(
    a: &mut [u32],
    b: &mut [u32],
    n: usize,
    p: u32,
    run: &Run,
) -> Result<Option<Vec<u32>>, Interrupt> {
    let Some(scale) = word::solve(b, a, n, p, run)? else {
        return Ok(None);
    };
    // det(A + x B) = det(B) · det(x I − (−B⁻¹ A)).
    for x in &mut *a {
        *x = subtract(0, *x, p);
    }
    let mut polynomial = characteristic_image(a, n, p, run)?;
    let scale = Multiplier::new(scale, p);
    for x in &mut polynomial {
        *x = scale.apply(*x, p);
    }
    Ok(Some(polynomial))
}

/// The characteristic coefficients, in increasing degree, of a square image.
pub(crate) fn characteristic_image(
    a: &mut [u32],
    n: usize,
    p: u32,
    run: &Run,
) -> Result<Vec<u32>, Interrupt> {
    hessenberg(a, n, p, run)?;
    characteristic(a, n, p, run)
}

/// Similarity transformations zero entries below the first subdiagonal.
fn hessenberg(a: &mut [u32], n: usize, p: u32, run: &Run) -> Result<(), Interrupt> {
    // The inner left shears commute: they all use the same pivot row.
    // Apply them first, then apply the right shears together as contiguous
    // row dots rather than repeatedly walking an entire matrix column.
    let mut factors = if n >= 16 { vec![0; n] } else { Vec::new() };
    for k in 1..n.saturating_sub(1) {
        run.check()?;
        let col = k - 1;
        let Some(pivot) = (k..n).find(|&i| a[i * n + col] != 0) else {
            continue;
        };
        if pivot != k {
            let (before, after) = a.split_at_mut(pivot * n);
            before[k * n..(k + 1) * n].swap_with_slice(&mut after[..n]);
            for row in a.chunks_exact_mut(n) {
                row.swap(k, pivot);
            }
        }
        let reciprocal = Multiplier::new(inverse(a[k * n + col], p), p);
        let mut nonzero = 0;
        for i in k + 1..n {
            let factor = reciprocal.apply(a[i * n + col], p);
            if !factors.is_empty() {
                factors[i] = factor;
            }
            if factor == 0 {
                continue;
            }
            nonzero += 1;
            let factor = Multiplier::new(factor, p);
            let (before, after) = a.split_at_mut(i * n);
            for (entry, &source) in after[col..n]
                .iter_mut()
                .zip(&before[k * n + col..(k + 1) * n])
            {
                *entry = subtract(*entry, factor.apply(source, p), p);
            }
            if factors.is_empty() {
                for row in a.chunks_exact_mut(n) {
                    row[k] = add(row[k], factor.apply(row[i], p), p);
                }
            }
        }
        if !factors.is_empty() && nonzero != 0 {
            let factors = &factors[k + 1..];
            if nonzero < 4 || nonzero < factors.len().div_ceil(4) {
                // No dense dot is needed if the column is already close
                // to Hessenberg form.
                for (i, &factor) in (k + 1..n).zip(factors) {
                    if factor != 0 {
                        let factor = Multiplier::new(factor, p);
                        for row in a.chunks_exact_mut(n) {
                            row[k] = add(row[k], factor.apply(row[i], p), p);
                        }
                    }
                }
                continue;
            }
            for row in a.chunks_exact_mut(n) {
                let mut dot = u128::from(row[k]);
                // At p < 2^31 each block of four products fits in a word.
                // The whole dot fits in two words for any feasible n.
                for (entries, factors) in row[k + 1..].chunks(4).zip(factors.chunks(4)) {
                    let block: u64 = entries
                        .iter()
                        .zip(factors)
                        .map(|(&a, &b)| u64::from(a) * u64::from(b))
                        .sum();
                    dot += u128::from(block);
                }
                row[k] = (dot % u128::from(p)) as u32;
            }
        }
    }
    Ok(())
}

/// Expand each leading principal minor of xI−H along its last column.
/// The subdiagonal is the only chain connecting an upper entry to that
/// column, so every shorter determinant has a scalar multiplier.
fn characteristic(h: &[u32], n: usize, p: u32, run: &Run) -> Result<Vec<u32>, Interrupt> {
    let mut leading = Vec::with_capacity(n + 1);
    leading.push(vec![1]);
    for k in 0..n {
        run.check()?;
        let previous = &leading[k];
        let mut current = vec![0; k + 2];
        current[1..].copy_from_slice(previous);
        subtract_scaled(&mut current, previous, h[k * n + k], p);
        let mut chain = 1;
        for j in (0..k).rev() {
            chain = multiply(chain, h[(j + 1) * n + j], p);
            if chain == 0 {
                break;
            }
            subtract_scaled(
                &mut current,
                &leading[j],
                multiply(chain, h[j * n + k], p),
                p,
            );
        }
        leading.push(current);
    }
    Ok(leading.pop().expect("at least the empty determinant"))
}

fn subtract_scaled(out: &mut [u32], input: &[u32], scalar: u32, p: u32) {
    let multiplier = Multiplier::new(scalar, p);
    for (out, &input) in out.iter_mut().zip(input) {
        *out = subtract(*out, multiplier.apply(input, p), p);
    }
}
