//! Multiply a dense modular polynomial by exact convolution. For small
//! coefficient bounds, avoid the large padded integers of Kronecker
//! substitution. Two transform primes suffice when the checked bound
//! on an integer coefficient is below their product.

use std::sync::OnceLock;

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
    if modulus == GCD_TRANSFORM_PRIME
        && let Some(product) = split_transform_product(a, b, len, run)?
    {
        return Ok(Some(product));
    }
    if modulus == GCD_TRANSFORM_PRIME
        && let Some(product) = multi_block_product(a, b, len, run)?
    {
        return Ok(Some(product));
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

/// Multiply a 2×2 polynomial matrix by one or two columns. Transform each
/// input just once and sum the two products before each inverse transform.
/// Padding is chosen for linear, not cyclic, convolution in every output.
pub(super) fn matrix_product<const C: usize>(
    left: [[&[u64]; 2]; 2],
    right: [[&[u64]; 2]; C],
    run: &Run,
) -> Result<Option<[[Vec<u64>; 2]; C]>, Interrupt> {
    let lengths = right.map(|column| {
        left.map(|row| (row[0].len() + column[0].len() - 1).max(row[1].len() + column[1].len() - 1))
    });
    let size = lengths
        .iter()
        .flatten()
        .copied()
        .max()
        .unwrap_or(0)
        .next_power_of_two();
    if size > 1 << 16 {
        return Ok(None);
    }
    let forward = |p: &[u64]| native_forward(p, size, run);
    let rows = [
        [forward(left[0][0])?, forward(left[0][1])?],
        [forward(left[1][0])?, forward(left[1][1])?],
    ];
    let mut result = std::array::from_fn(|_| std::array::from_fn(|_| Vec::new()));
    let norm = pow::<GCD_TRANSFORM_PRIME>(size as u64, GCD_TRANSFORM_PRIME - 2);
    for (i, column) in right.iter().enumerate() {
        let x = forward(column[0])?;
        let y = forward(column[1])?;
        for (j, [a, b]) in rows.iter().enumerate() {
            let mut values: Vec<_> = a
                .iter()
                .zip(b)
                .zip(x.iter().zip(&y))
                .map(|((&a, &b), (&x, &y))| center(native_mul(a, x) + native_mul(b, y)))
                .collect();
            transform_reversed::<true>(&mut values, run)?;
            values.truncate(lengths[i][j]);
            result[i][j] = native_normalize(&values, norm as i32);
        }
    }
    Ok(Some(result))
}

/// A wide product with a short enough operand can use two native-field
/// transforms rather than two larger transforms in each of two CRT fields.
/// Take the largest first block that still fits a linear convolution.
fn split_transform_product(
    a: &[u64],
    b: &[u64],
    len: usize,
    run: &Run,
) -> Result<Option<Vec<u64>>, Interrupt> {
    const CAPACITY: usize = 1 << 16;
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if short.len() > CAPACITY / 2 || len <= CAPACITY || len > 2 * CAPACITY - short.len() + 1 {
        return Ok(None);
    }
    let split = CAPACITY + 1 - short.len();
    let (low, high) = long.split_at(split);
    let tail_len = len - split;
    let short = native_forward(short, CAPACITY, run)?;
    // In the bit-reversed spectrum the prefix contains exactly the
    // frequencies for the shorter transform. The short operand fits
    // both lengths, so its forward transform is shared by both blocks.
    let block = |input, output: usize| {
        let size = output.next_power_of_two();
        let mut values = native_forward(input, size, run)?;
        for (value, &s) in values.iter_mut().zip(&short) {
            *value = native_mul(*value, s);
        }
        transform_reversed::<true>(&mut values, run)?;
        let norm = pow::<GCD_TRANSFORM_PRIME>(size as u64, GCD_TRANSFORM_PRIME - 2);
        Ok::<_, Interrupt>(native_normalize(&values[..output], norm as i32))
    };
    let mut product = block(low, CAPACITY)?;
    let tail = block(high, tail_len)?;
    product.resize(len, 0);
    for (coefficient, term) in product[split..].iter_mut().zip(tail) {
        let sum = *coefficient + term;
        *coefficient = sum.min(sum.wrapping_sub(GCD_TRANSFORM_PRIME));
    }
    Ok(Some(product))
}

/// Exact overlap-add for products beyond the two-block native path.
/// Each operand block is transformed once. Products at the same block
/// offset are added in the spectrum before a single inverse.
fn multi_block_product(
    a: &[u64],
    b: &[u64],
    len: usize,
    run: &Run,
) -> Result<Option<Vec<u64>>, Interrupt> {
    const SIZE: usize = 1 << 16;
    const BLOCK: usize = SIZE / 2;
    const MAX: usize = 4 * BLOCK;
    let long = a.len().max(b.len());
    let short = a.len().min(b.len());
    // Prefer the existing paths for products within one operand width
    // and avoid full-block padding for very short inputs.
    if long <= SIZE || short < BLOCK / 4 || long > MAX {
        return Ok(None);
    }
    let prepare = |coeffs: &[u64]| -> Result<Vec<_>, Interrupt> {
        coeffs
            .chunks(BLOCK)
            .map(|c| Ok((c.len(), native_forward(c, SIZE, run)?)))
            .collect()
    };
    let a = prepare(a)?;
    let b = prepare(b)?;
    let mut output = vec![0; len];
    for k in 0..a.len() + b.len() - 1 {
        let start = (k + 1).saturating_sub(b.len());
        let end = (k + 1).min(a.len());
        let pairs = a[start..end]
            .iter()
            .zip(b[k + 1 - end..k + 1 - start].iter().rev());
        // A shorter convolution uses the prefix of each bit-reversed
        // spectrum. Choose the smallest length valid for the diagonal.
        let output_len = pairs
            .clone()
            .map(|((p, _), (q, _))| p + q - 1)
            .max()
            .expect("a block diagonal is nonempty");
        let size = output_len.next_power_of_two();
        let mut values = vec![0; size];
        for ((_, x), (_, y)) in pairs {
            for (out, (&x, &y)) in values.iter_mut().zip(x.iter().zip(y)) {
                *out += native_mul(x, y);
            }
        }
        // At most four balanced values were added per frequency.
        if end - start > 1 {
            for value in &mut values {
                *value = fold_native(*value);
            }
        }
        transform_reversed::<true>(&mut values, run)?;
        let norm = center(pow::<GCD_TRANSFORM_PRIME>(size as u64, GCD_TRANSFORM_PRIME - 2) as i32);
        for (out, value) in output[k * BLOCK..].iter_mut().zip(&values[..output_len]) {
            let signed = native_mul(*value, norm);
            let sum = *out + (signed + i32::from(signed < 0) * NATIVE) as u64;
            *out = sum.min(sum.wrapping_sub(GCD_TRANSFORM_PRIME));
        }
    }
    Ok(Some(output))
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
    if M == GCD_TRANSFORM_PRIME {
        let mut a = native_forward(a, size, run)?;
        let b = native_forward(b, size, run)?;
        for (a, b) in a.iter_mut().zip(b) {
            *a = native_mul(*a, b);
        }
        transform_reversed::<true>(&mut a, run)?;
        let norm = pow::<M>(size as u64, M - 2);
        return Ok(native_normalize(&a, norm as i32));
    }
    let (mut a, mut b) = (read(a), read(b));
    transform::<M>(&mut a, false, run)?;
    transform::<M>(&mut b, false, run)?;
    for (x, y) in a.iter_mut().zip(b) {
        *x = (*x * y) % M;
    }
    transform::<M>(&mut a, true, run)?;
    let norm = pow::<M>(size as u64, M - 2);
    for x in &mut a {
        *x = (*x * norm) % M;
    }
    Ok(a)
}

// Balanced representatives in [-32768, 32768] keep their products in
// signed 32 bits, so the transform can operate on four lanes at a time.
const _: () = assert!(GCD_TRANSFORM_PRIME == (1 << 16) + 1);
const NATIVE: i32 = GCD_TRANSFORM_PRIME as i32;

#[inline]
pub(super) fn center(x: i32) -> i32 {
    x - (i32::from(x > 32_768) - i32::from(x < -32_768)) * NATIVE
}

#[inline]
pub(super) fn fold_native(value: i32) -> i32 {
    // 2^16 = -1 in this field. For |value| <= 2^30 + 2^15 the folded
    // result lies between -2^14 and 2^16 + 2^14.
    let folded = (value & 0xffff) - (value >> 16);
    folded - i32::from(folded > 32_768) * NATIVE
}

#[inline]
pub(super) fn native_mul(x: i32, y: i32) -> i32 {
    fold_native(x * y)
}

fn native_forward(p: &[u64], size: usize, run: &Run) -> Result<Vec<i32>, Interrupt> {
    let mut values = vec![0; size];
    for (out, &c) in values.iter_mut().zip(p) {
        debug_assert!(c < GCD_TRANSFORM_PRIME);
        *out = center(c as i32);
    }
    transform_reversed::<false>(&mut values, run)?;
    Ok(values)
}

fn native_normalize(values: &[i32], norm: i32) -> Vec<u64> {
    let norm = center(norm);
    values
        .iter()
        .map(|&v| {
            let v = native_mul(v, norm);
            (v + i32::from(v < 0) * NATIVE) as u64
        })
        .collect()
}

/// Forward decimation in frequency gives bit-reversed outputs; inverse
/// decimation in time consumes them in that same order. Pointwise
/// multiplication needs no bit permutation between the transforms.
fn transform_reversed<const INVERSE: bool>(values: &mut [i32], run: &Run) -> Result<(), Interrupt> {
    let stages = values.len().trailing_zeros();
    let use_base = stages >= 2;
    if INVERSE && use_base {
        run.check()?;
        base_four::<true>(values);
    }
    let begin = if INVERSE && use_base { 2 } else { 0 };
    let end = if !INVERSE && use_base {
        stages - 2
    } else {
        stages
    };
    for stage in begin..end {
        run.check()?;
        let log_width = if INVERSE { stage + 1 } else { stages - stage };
        let width = 1 << log_width;
        let roots = native_roots::<INVERSE>(log_width);
        for block in values.chunks_exact_mut(width) {
            let (left, right) = block.split_at_mut(width / 2);
            for ((x, y), &w) in left.iter_mut().zip(right).zip(roots) {
                let u = *x;
                let v = if INVERSE { native_mul(*y, w) } else { *y };
                *x = center(u + v);
                let minus = center(u - v);
                *y = if INVERSE { minus } else { native_mul(minus, w) };
            }
        }
    }
    if !INVERSE && use_base {
        run.check()?;
        base_four::<false>(values);
    }
    Ok(())
}

// The width-two and width-four stages together are a four-point DFT.
// Only the odd difference needs the fourth root of unity; the other
// twiddles are one. Fold the final sums rather than both stages' sums.
// Keep the forward output and inverse input in the same bit-reversed order.
fn base_four<const INVERSE: bool>(values: &mut [i32]) {
    const ROOT_CANONICAL: i32 =
        pow::<GCD_TRANSFORM_PRIME>(GENERATOR, (GCD_TRANSFORM_PRIME - 1) / 4) as i32;
    const ROOT: i32 = if ROOT_CANONICAL > 32_768 {
        ROOT_CANONICAL - NATIVE
    } else {
        ROOT_CANONICAL
    };
    for [a, b, c, d] in values.as_chunks_mut::<4>().0 {
        if INVERSE {
            let u = *a + *b;
            let v = *a - *b;
            let x = *c + *d;
            let y = fold_native((*c - *d) * -ROOT);
            *a = fold_native(u + x);
            *b = fold_native(v + y);
            *c = fold_native(u - x);
            *d = fold_native(v - y);
        } else {
            let u = *a + *c;
            let v = *b + *d;
            let x = *a - *c;
            let y = fold_native((*b - *d) * ROOT);
            *a = fold_native(u + v);
            *b = fold_native(u - v);
            *c = fold_native(x + y);
            *d = fold_native(x - y);
        }
    }
}

/// The native transform field supports just sixteen stage widths. Build
/// a stage on first use; all convolutions at that width use the same roots.
fn native_roots<const INVERSE: bool>(log_width: u32) -> &'static [i32] {
    type Stages = [OnceLock<Box<[i32]>>; 16];
    static ROOTS: [Stages; 2] = [const { [const { OnceLock::new() }; 16] }; 2];
    ROOTS[usize::from(INVERSE)][log_width as usize - 1].get_or_init(|| {
        const M: u64 = GCD_TRANSFORM_PRIME;
        let width = 1 << log_width;
        let stride = (M - 1) / width;
        let root =
            center(pow::<M>(GENERATOR, if INVERSE { M - 1 - stride } else { stride }) as i32);
        let mut values = vec![1; width as usize / 2];
        for i in 1..values.len() {
            values[i] = native_mul(values[i - 1], root);
        }
        values.into_boxed_slice()
    })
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
