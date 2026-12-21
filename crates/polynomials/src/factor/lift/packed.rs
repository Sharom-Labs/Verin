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
    let product = pack(a, width).multiply(&pack(b, width), run)?;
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

fn pack(values: &[u64], width: usize) -> Integer {
    let mut words = vec![0u64; (values.len() * width).div_ceil(64)];
    for (i, &value) in values.iter().enumerate() {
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
