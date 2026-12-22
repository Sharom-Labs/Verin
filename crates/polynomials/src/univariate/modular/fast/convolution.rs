//! Multiply a dense modular polynomial by exact convolution. For small
//! coefficient bounds, avoid the large padded integers of Kronecker
//! substitution. Two transform primes suffice when the checked bound
//! on an integer coefficient is below their product.

use verin_execution::{Interrupt, Run};

use crate::univariate::GCD_TRANSFORM_PRIME;

const P: u64 = 998_244_353; // 119 * 2^23 + 1
const Q: u64 = 1_004_535_809; // 479 * 2^21 + 1
const GENERATOR: u64 = 3; // primitive root for both primes
const P_INVERSE_MOD_Q: u64 = pow::<Q>(P, Q - 2);

const fn pow<const M: u64>(mut a: u64, mut e: u64) -> u64 {
    let mut value = 1;
    while e != 0 {
        if e & 1 != 0 {
            value = (value * a) % M;
        }
        a = (a * a) % M;
        e >>= 1;
    }
    value
}

pub(super) fn multiply(
    a: &[u64],
    b: &[u64],
    modulus: u64,
    run: &Run,
) -> Result<Option<Vec<u64>>, Interrupt> {
    let short = a.len().min(b.len());
    if short == 0 || (modulus != GCD_TRANSFORM_PRIME && short < 256) {
        return Ok(None);
    }
    let Some(len) = a.len().checked_add(b.len() - 1) else {
        return Ok(None);
    };
    let Some(size) = len.checked_next_power_of_two().filter(|&n| n <= 1 << 21) else {
        return Ok(None);
    };
    if modulus == GCD_TRANSFORM_PRIME && short < 64 {
        let (small, wide) = if a.len() < b.len() { (a, b) } else { (b, a) };
        let mut coefficients = vec![0; len];
        for (i, &factor) in small.iter().enumerate() {
            run.check()?;
            for (out, &value) in coefficients[i..].iter_mut().zip(wide) {
                *out += factor * value;
            }
        }
        for value in &mut coefficients {
            *value %= GCD_TRANSFORM_PRIME;
        }
        return Ok(Some(coefficients));
    }
    if modulus == GCD_TRANSFORM_PRIME && size <= 1 << 16 {
        let mut coefficients = convolve::<GCD_TRANSFORM_PRIME>(a, b, size, run)?;
        coefficients.truncate(len);
        return Ok(Some(coefficients));
    }
    let m = u128::from(modulus - 1);
    let bound = (m * m).saturating_mul(a.len().min(b.len()) as u128);
    if bound >= u128::from(P * Q) {
        return Ok(None);
    }
    let mut left = convolve::<P>(a, b, size, run)?;
    left.truncate(len);
    if bound < u128::from(P) {
        for coefficient in &mut left {
            *coefficient %= modulus;
        }
    } else {
        let right = convolve::<Q>(a, b, size, run)?;
        for (x, y) in left.iter_mut().zip(right) {
            // x < P < Q; keep the difference nonnegative. Reconstruct in
            // [0, P*Q), then reduce into the requested coefficient field.
            let multiple = ((y + Q - *x) * P_INVERSE_MOD_Q) % Q;
            *x = (*x + P * multiple) % modulus;
        }
    }
    Ok(Some(left))
}

fn convolve<const M: u64>(
    a: &[u64],
    b: &[u64],
    size: usize,
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    let read = |p: &[u64]| {
        let mut out = vec![0; size];
        for (out, &c) in out.iter_mut().zip(p) {
            *out = c % M;
        }
        out
    };
    let (mut a, mut b) = (read(a), read(b));
    if M == GCD_TRANSFORM_PRIME {
        transform_reversed::<M, false>(&mut a, run)?;
        transform_reversed::<M, false>(&mut b, run)?;
    } else {
        transform::<M>(&mut a, false, run)?;
        transform::<M>(&mut b, false, run)?;
    }
    for (x, y) in a.iter_mut().zip(b) {
        *x = (*x * y) % M;
    }
    if M == GCD_TRANSFORM_PRIME {
        transform_reversed::<M, true>(&mut a, run)?;
    } else {
        transform::<M>(&mut a, true, run)?;
    }
    let norm = pow::<M>(size as u64, M - 2);
    for x in &mut a {
        *x = (*x * norm) % M;
    }
    Ok(a)
}

/// Forward decimation in frequency gives bit-reversed outputs; inverse
/// decimation in time consumes them in that same order. Pointwise
/// multiplication needs no bit permutation between the transforms.
fn transform_reversed<const M: u64, const INVERSE: bool>(
    values: &mut [u64],
    run: &Run,
) -> Result<(), Interrupt> {
    let stages = values.len().trailing_zeros();
    let mut roots = vec![1; values.len() / 2];
    for stage in 0..stages {
        run.check()?;
        let width = 1 << if INVERSE { stage + 1 } else { stages - stage };
        let half = width / 2;
        let stride = (M - 1) / width as u64;
        let root = pow::<M>(GENERATOR, if INVERSE { M - 1 - stride } else { stride });
        for i in 1..half {
            roots[i] = roots[i - 1] * root % M;
        }
        for block in values.chunks_exact_mut(width) {
            let (left, right) = block.split_at_mut(half);
            for ((x, y), &w) in left.iter_mut().zip(right).zip(&roots) {
                let u = *x;
                let v = if INVERSE { *y * w % M } else { *y };
                let plus = u + v;
                let minus = u + M - v;
                *x = plus.min(plus.wrapping_sub(M));
                let minus = minus.min(minus.wrapping_sub(M));
                *y = if INVERSE { minus } else { minus * w % M };
            }
        }
    }
    Ok(())
}

fn transform<const M: u64>(values: &mut [u64], inverse: bool, run: &Run) -> Result<(), Interrupt> {
    let n = values.len();
    let shift = usize::BITS - n.trailing_zeros();
    for i in 1..n {
        let j = i.reverse_bits() >> shift;
        if i < j {
            values.swap(i, j);
        }
    }
    let mut roots = vec![1; n / 2];
    for cyclic in 1..=n.trailing_zeros() {
        run.check()?;
        let width = 1 << cyclic;
        let half = width / 2;
        let step = (M - 1) / width as u64;
        let w = pow::<M>(GENERATOR, if inverse { M - 1 - step } else { step });
        for i in 1..half {
            roots[i] = roots[i - 1] * w % M;
        }
        for block in values.chunks_exact_mut(width) {
            let (left, right) = block.split_at_mut(half);
            for ((x, y), &w) in left.iter_mut().zip(right).zip(&roots) {
                let u = *x;
                let v = *y * w % M;
                let plus = u + v;
                let minus = u + M - v;
                *x = plus.min(plus.wrapping_sub(M));
                *y = minus.min(minus.wrapping_sub(M));
            }
        }
    }
    Ok(())
}
