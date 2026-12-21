//! Exact convolution modulo the Goldilocks prime. This is integer
//! multiplication, not a floating-point approximation of its coefficients.

use verin_execution::{Interrupt, Run};

const EPSILON: u64 = (1 << 32) - 1;
const PRIME: u64 = u64::MAX - EPSILON + 1;
const GENERATOR: u64 = 7;
const CHECK_INTERVAL: usize = 4096;
// A coefficient contains at most min(digits_a, digits_b) terms, which
// is at most order/2 when digits_a + digits_b - 1 <= order and order
// is even. In every layout (order/2)*(2^bits - 1)^2 is below PRIME.
const LAYOUTS: [(usize, usize); 4] = [(25, 1 << 15), (24, 1 << 17), (23, 1 << 19), (22, 1 << 21)];
const _: () = {
    let mut i = 0;
    while i < LAYOUTS.len() {
        let (bits, order) = LAYOUTS[i];
        let max_digit = (1u128 << bits) - 1;
        assert!((order / 2) as u128 * max_digit * max_digit < PRIME as u128);
        assert!((PRIME - 1).is_multiple_of(order as u64));
        i += 1;
    }
};

pub(super) fn layout(a: usize, b: usize) -> Option<(usize, usize)> {
    for (bits, max_order) in LAYOUTS {
        let len = |n: usize| n.checked_mul(64).map(|n| n.div_ceil(bits));
        let needed = len(a)?.checked_add(len(b)?)?.checked_sub(1)?;
        if needed <= max_order {
            return Some((bits, needed.next_power_of_two()));
        }
    }
    None
}

#[inline]
fn add(a: u64, b: u64) -> u64 {
    let (sum, overflow) = a.overflowing_add(b);
    let sum = sum + if overflow { EPSILON } else { 0 };
    if sum >= PRIME { sum - PRIME } else { sum }
}

#[inline]
fn sub(a: u64, b: u64) -> u64 {
    let (diff, borrow) = a.overflowing_sub(b);
    diff.wrapping_sub(if borrow { EPSILON } else { 0 })
}

#[inline]
fn mul(a: u64, b: u64) -> u64 {
    let product = u128::from(a) * u128::from(b);
    let high = (product >> 64) as u64;
    // 2^64 = 2^32 - 1 and 2^96 = -1 modulo PRIME. The low
    // half may be noncanonical, but `add` also reduces that case.
    let (low, borrow) = (product as u64).overflowing_sub(high >> 32);
    let low = low.wrapping_sub(if borrow { EPSILON } else { 0 });
    add(low, (high & EPSILON) * EPSILON)
}

fn power(mut a: u64, mut exponent: u64) -> u64 {
    let mut value = 1;
    while exponent != 0 {
        if exponent & 1 != 0 {
            value = mul(value, a);
        }
        a = mul(a, a);
        exponent >>= 1;
    }
    value
}

// Stages use roots[half..2*half]. Even powers are already in the
// previous stage: advancing by stashing just the odd powers halves the
// number of modular products in this setup.
fn roots(order: usize, inverse: bool, run: &Run) -> Result<Vec<u64>, Interrupt> {
    let mut table = vec![1; order];
    let mut half = 2;
    while half < order {
        let exp = (PRIME - 1) / (2 * half) as u64;
        let step = power(GENERATOR, if inverse { PRIME - 1 - exp } else { exp });
        let (previous, stage) = table[..2 * half].split_at_mut(half);
        for (src, pairs) in previous[half / 2..]
            .chunks(CHECK_INTERVAL)
            .zip(stage.chunks_mut(2 * CHECK_INTERVAL))
        {
            run.check()?;
            for (&even, pair) in src.iter().zip(pairs.as_chunks_mut::<2>().0) {
                *pair = [even, mul(even, step)];
            }
        }
        half *= 2;
    }
    Ok(table)
}

// Decimation in frequency forwards, decimation in time backwards:
// the pointwise product is in bit-reversed order, avoiding a permutation.
fn butterfly<const INVERSE: bool>(
    data: &mut [u64],
    roots: &[u64],
    run: &Run,
) -> Result<(), Interrupt> {
    let mut half = if INVERSE { 1 } else { data.len() / 2 };
    while half > 0 && half < data.len() {
        let twiddles = &roots[half..2 * half];
        for blocks in data.chunks_mut((2 * half).max(2 * CHECK_INTERVAL)) {
            for (i, block) in blocks.chunks_mut(2 * half).enumerate() {
                let (left, right) = block.split_at_mut(half);
                for (j, ((left, right), twiddles)) in left
                    .chunks_mut(CHECK_INTERVAL)
                    .zip(right.chunks_mut(CHECK_INTERVAL))
                    .zip(twiddles.chunks(CHECK_INTERVAL))
                    .enumerate()
                {
                    if i == 0 || j != 0 {
                        run.check()?;
                    }
                    for ((a, b), &w) in left.iter_mut().zip(right).zip(twiddles) {
                        let x = *a;
                        let y = if INVERSE { mul(*b, w) } else { *b };
                        *a = add(x, y);
                        let diff = sub(x, y);
                        *b = if INVERSE { diff } else { mul(diff, w) };
                    }
                }
            }
        }
        half = if INVERSE { half * 2 } else { half / 2 };
    }
    Ok(())
}

fn load(words: &[u64], bits: usize, order: usize, run: &Run) -> Result<Vec<u64>, Interrupt> {
    let mut result = vec![0; order];
    let mut at = result.iter_mut();
    let mask = (1 << bits) - 1;
    let mut pending = 0u128;
    let mut held = 0;
    for block in words.chunks(CHECK_INTERVAL) {
        run.check()?;
        for &word in block {
            pending |= u128::from(word) << held;
            held += 64;
            while held >= bits {
                *at.next().unwrap() = pending as u64 & mask;
                held -= bits;
                pending >>= bits;
            }
        }
    }
    if held != 0 {
        *at.next().unwrap() = pending as u64;
    }
    Ok(result)
}

pub(super) fn multiply(
    a: &[u64],
    b: &[u64],
    square: bool,
    (bits, order): (usize, usize),
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    run.check()?;
    let forward = roots(order, false, run)?;
    let mut x = load(a, bits, order, run)?;
    butterfly::<false>(&mut x, &forward, run)?;
    if square {
        for chunk in x.chunks_mut(CHECK_INTERVAL) {
            run.check()?;
            for x in chunk {
                *x = mul(*x, *x);
            }
        }
    } else {
        let mut y = load(b, bits, order, run)?;
        butterfly::<false>(&mut y, &forward, run)?;
        for (x, y) in x.chunks_mut(CHECK_INTERVAL).zip(y.chunks(CHECK_INTERVAL)) {
            run.check()?;
            for (x, &y) in x.iter_mut().zip(y) {
                *x = mul(*x, y);
            }
        }
    }
    drop(forward);
    butterfly::<true>(&mut x, &roots(order, true, run)?, run)?;

    let inverse_order = power(order as u64, PRIME - 2);
    let total_words = a.len() + b.len();
    let mut out = Vec::with_capacity(total_words);
    let mut held = 0;
    let mut pending = 0u128;
    let mut carry = 0;
    let mask = (1 << bits) - 1;
    let digits = (total_words * 64).div_ceil(bits);
    // A final carry may need a slot beyond the last coefficient.
    for (i, coefficient) in x
        .into_iter()
        .chain(std::iter::once(0))
        .take(digits)
        .enumerate()
    {
        if i % CHECK_INTERVAL == 0 {
            run.check()?;
        }
        let sum = u128::from(mul(coefficient, inverse_order)) + carry;
        carry = sum >> bits;
        pending |= (sum & mask) << held;
        held += bits;
        if held >= 64 {
            out.push(pending as u64);
            held -= 64;
            pending >>= 64;
        }
    }
    debug_assert_eq!(out.len(), total_words);
    debug_assert_eq!(carry | pending, 0);
    Ok(out)
}
