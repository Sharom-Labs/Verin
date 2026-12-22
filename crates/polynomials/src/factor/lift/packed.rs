//! Exact convolution of nonnegative word coefficients. Tightly packed
//! Kronecker substitution uses only as many bits per slot as the product
//! needs, and reads the result directly into the reusable digit buffer.

use verin_arithmetic::Integer;
use verin_execution::{Interrupt, Run};

pub(super) fn multiply(
    a: &[u64],
    b: &[u64],
    modulus: u64,
    output: &mut [u128],
    run: &Run,
) -> Result<(), Interrupt> {
    let bits = (64 - modulus.leading_zeros()) as usize;
    let count = a.len().min(b.len());
    let width = 2 * bits + (usize::BITS - count.leading_zeros()) as usize;
    debug_assert!(width < 128);
    let product = pack(a.iter().copied(), width).multiply(&pack(b.iter().copied(), width), run)?;
    let words = product.magnitude_limbs();
    let mask = (1u128 << width) - 1;
    for (i, slot) in output.iter_mut().enumerate() {
        let bit = i * width;
        let word = bit / 64;
        let shift = bit % 64;
        let get = |j| u128::from(words.get(j).copied().unwrap_or_default());
        let mut digit = (get(word) | (get(word + 1) << 64)) >> shift;
        if shift != 0 && width + shift > 128 {
            digit |= get(word + 2) << (128 - shift);
        }
        *slot = digit & mask;
    }
    Ok(())
}

fn pack(values: impl ExactSizeIterator<Item = u64>, width: usize) -> Integer {
    let mut words = vec![0u64; (values.len() * width).div_ceil(64)];
    for (i, value) in values.enumerate() {
        let bit = i * width;
        let word = bit / 64;
        let shift = bit % 64;
        words[word] |= value << shift;
        if shift != 0 && width + shift > 64 {
            words[word + 1] |= value >> (64 - shift);
        }
    }
    Integer::from_sign_and_limbs(false, words)
}

// Digit corrections over the lift's base field have small coefficients
// throughout. Decode the packed product straight into the delayed u32
// remainder buffer instead of doing a second schoolbook convolution.
pub(super) fn multiply_digits(
    a: &[u32],
    b: &[u32],
    prime: u32,
    output: &mut [u32],
    run: &Run,
) -> Result<(), Interrupt> {
    let bits = (32 - prime.leading_zeros()) as usize;
    let count = a.len().min(b.len());
    let width = 2 * bits + (usize::BITS - count.leading_zeros()) as usize;
    let pack_digits = |row: &[u32]| pack(row.iter().copied().map(u64::from), width);
    let product = pack_digits(a).multiply(&pack_digits(b), run)?;
    let words = product.magnitude_limbs();
    let mask = (1 << width) - 1;
    for (i, slot) in output.iter_mut().enumerate() {
        let index = i * width;
        let shift = index % 64;
        let low = words.get(index / 64).copied().unwrap_or(0) >> shift;
        let high = if shift + width > 64 {
            words.get(index / 64 + 1).copied().unwrap_or(0) << (64 - shift)
        } else {
            0
        };
        *slot = ((low | high) & mask) as u32;
    }
    Ok(())
}
