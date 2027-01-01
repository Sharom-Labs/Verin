//! Exact products of long dense polynomials by number-theoretic transforms
//! modulo word-size primes (Pollard, "The fast Fourier transform in a
//! finite field", 1971), combined by the Chinese remainder theorem.
//!
//! The number of primes follows from a bound on the product's coefficients,
//! so the results are proved, not merely probable. For coefficients of a
//! few words this needs `O(n log n)` word operations. Kronecker
//! substitution instead multiplies two integers of `n` slots, with the
//! exponent of the integer product: Karatsuba's 1.585 in the portable
//! backend. For coefficients so wide that reducing them modulo many primes
//! dominates, Kronecker substitution remains better.

mod convolution;
mod field;
mod reconstruct;

use verin_arithmetic::Integer;
use verin_execution::{EngineMemory, Interrupt, Run, map_in_order};
use verin_number_theory::remainder_u64;

use field::{FIELDS, Field, PRIME_BITS};
use reconstruct::Reconstruction;

/// Below this many coefficients in the shorter factor no transform is tried
/// (to be measured).
pub(super) const MINIMUM_LENGTH: usize = 64;

/// Longest transform: 2^24 coefficients of eight bytes, twice or three times
/// per prime.
const MAXIMUM_SIZE: usize = 1 << 24;

/// Total transform length from which the primes' images are taken in
/// parallel when the run has threads (to be measured).
const PARALLEL_LENGTH: usize = 1 << 15;

/// Coefficients between two cancellation checks.
const COEFFICIENTS_PER_CHECK: usize = 4096;

/// The primes of the transforms' fields, largest first. In these fields
/// products need one transform length and no reconstruction.
pub(super) fn field_primes() -> impl Iterator<Item = u64> {
    FIELDS.iter().map(|&(prime, _)| prime)
}

/// The product, not normalized, of two nonempty integer coefficient lists,
/// or `None` when another method is expected to be faster or the
/// coefficients are too wide.
pub(super) fn multiply_integers(
    left: &[Integer],
    right: &[Integer],
    run: &Run,
) -> Result<Option<Vec<Integer>>, Interrupt> {
    let short = left.len().min(right.len());
    let long = left.len().max(right.len());
    if short < MINIMUM_LENGTH {
        return Ok(None);
    }
    // |c| < 2^(bits - 1) for every coefficient c of the product, and the
    // primes' product must exceed 2 |c|.
    let bits = bit_length(left) + bit_length(right) + count_bits(short) + 1;
    let Some(count) = prime_count(bits) else {
        return Ok(None);
    };
    let length = long + short - 1;
    if !is_faster(short, long, count, bits.div_ceil(64) as usize, run) {
        return Ok(None);
    }
    let same = std::ptr::eq(left, right);
    let read = |values: &[Integer], prime: u64| -> Result<Vec<u64>, Interrupt> {
        let mut residues = Vec::with_capacity(values.len());
        for chunk in values.chunks(COEFFICIENTS_PER_CHECK) {
            run.check()?;
            residues.extend(chunk.iter().map(|value| remainder_u64(value, prime)));
        }
        Ok(residues)
    };
    let image = |field: &Field| {
        let other = if same {
            None
        } else {
            Some(read(right, field.prime)?)
        };
        convolution::product(read(left, field.prime)?, other, length, field, run)
    };
    let Some(images) = images(count, length, image, run)? else {
        return Ok(None);
    };
    let reconstruction = Reconstruction::new(count);
    let mut limbs = Vec::with_capacity(count);
    let mut result = Vec::with_capacity(length);
    combine(&images, length, &reconstruction, run, |digits| {
        result.push(reconstruction.integer(digits, &mut limbs));
    })?;
    Ok(Some(result))
}

/// Whether [`multiply_residues`] is expected to need fewer operations than
/// the schoolbook product, for factors of these lengths (to be measured).
pub(super) fn prefers_residues(short: usize, long: usize, modulus: u64) -> bool {
    if short < MINIMUM_LENGTH {
        return false;
    }
    let Some(length) = short.checked_add(long - 1).filter(|&n| n <= MAXIMUM_SIZE) else {
        return false;
    };
    let count = if Field::with_prime(modulus).is_some() {
        Some(1)
    } else {
        residue_primes(short, modulus)
    };
    let Some(count) = count else {
        return false;
    };
    let transforms = transform_cost(length, count as u64) + 6 * (count * length) as u64;
    transforms < (short as u64).saturating_mul(2 * long as u64)
}

/// The number of primes for a product of reduced residues.
fn residue_primes(short: usize, modulus: u64) -> Option<usize> {
    let width = u64::from(u64::BITS - (modulus - 1).leading_zeros());
    prime_count(2 * width + count_bits(short))
}

/// The product modulo `modulus`, any positive word, of two nonempty lists
/// of reduced residues; not normalized. `None` for short or overlong
/// factors.
pub(super) fn multiply_residues(
    left: &[u64],
    right: &[u64],
    modulus: u64,
    run: &Run,
) -> Result<Option<Vec<u64>>, Interrupt> {
    let short = left.len().min(right.len());
    if short < MINIMUM_LENGTH {
        return Ok(None);
    }
    let length = left.len() + right.len() - 1;
    let same = std::ptr::eq(left, right);
    if let Some(field) = Field::with_prime(modulus) {
        let Some(_account) = reserve(1, length, run) else {
            return Ok(None);
        };
        let other = (!same).then(|| right.to_vec());
        return convolution::product(left.to_vec(), other, length, &field, run).map(Some);
    }
    let Some(count) = residue_primes(short, modulus) else {
        return Ok(None);
    };
    let image = |field: &Field| {
        let read = |values: &[u64]| -> Vec<u64> {
            values.iter().map(|&value| value % field.prime).collect()
        };
        let other = (!same).then(|| read(right));
        convolution::product(read(left), other, length, field, run)
    };
    let Some(images) = images(count, length, image, run)? else {
        return Ok(None);
    };
    let reconstruction = Reconstruction::new(count);
    let mut result = Vec::with_capacity(length);
    combine(&images, length, &reconstruction, run, |digits| {
        result.push(reconstruction.residue(digits, modulus));
    })?;
    Ok(Some(result))
}

/// The products in the first `count` fields, or `None` when they don't fit
/// the memory limits.
fn images(
    count: usize,
    length: usize,
    image: impl Fn(&Field) -> Result<Vec<u64>, Interrupt> + Sync,
    run: &Run,
) -> Result<Option<Vec<Vec<u64>>>, Interrupt> {
    let Some(_account) = reserve(count, length, run) else {
        return Ok(None);
    };
    let fields: Vec<Field> = (0..count).map(Field::new).collect();
    if run.threads() > 1 && count > 1 && count * length >= PARALLEL_LENGTH {
        return map_in_order(run, &fields, |_, field| image(field)).map(Some);
    }
    let mut result = Vec::with_capacity(count);
    for field in &fields {
        result.push(image(field)?);
    }
    Ok(Some(result))
}

/// Calls `finish` with the mixed-radix digits of each coefficient.
fn combine(
    images: &[Vec<u64>],
    length: usize,
    reconstruction: &Reconstruction,
    run: &Run,
    mut finish: impl FnMut(&[u64]),
) -> Result<(), Interrupt> {
    let mut residues = vec![0; images.len()];
    let mut digits = Vec::with_capacity(images.len());
    for index in 0..length {
        if index.is_multiple_of(COEFFICIENTS_PER_CHECK) {
            run.check()?;
        }
        for (residue, image) in residues.iter_mut().zip(images) {
            *residue = image[index];
        }
        reconstruction.digits(&residues, &mut digits);
        finish(&digits);
    }
    Ok(())
}

/// The least number of primes whose product exceeds `2^bits`.
fn prime_count(bits: u64) -> Option<usize> {
    let count = (bits + 1).div_ceil(PRIME_BITS) as usize;
    (count <= FIELDS.len()).then_some(count.max(1))
}

fn bit_length(values: &[Integer]) -> u64 {
    values.iter().map(Integer::bit_length).max().unwrap_or(0)
}

/// `count <= 2^count_bits(count)`.
fn count_bits(count: usize) -> u64 {
    u64::from(usize::BITS - count.leading_zeros())
}

/// Compares estimated word products: three transforms of `count` images
/// and the combination, against one product of packed integers. The
/// constants are operation counts of the inner loops, to be replaced by
/// measured crossovers.
fn is_faster(short: usize, long: usize, count: usize, slot: usize, run: &Run) -> bool {
    let (short_limbs, long_limbs) = (short.saturating_mul(slot), long.saturating_mul(slot));
    if Integer::prefers_native_product(short_limbs, long_limbs, run) {
        // The native library has its own fast Fourier transform.
        return false;
    }
    let count = count as u64;
    let transforms = transform_cost(short + long - 1, count);
    let combination = 3 * count * count * (short + long) as u64;
    transforms.saturating_add(combination) < packed_cost(short_limbs, long_limbs)
}

/// Word products of `count` convolutions: three transforms each, three
/// products per butterfly, and the pointwise work.
fn transform_cost(length: usize, count: u64) -> u64 {
    let mut size = length.next_power_of_two() as u64;
    let depth = u64::from(size.ilog2());
    if convolution::saves_a_quarter(length) {
        size = size / 4 * 3;
    }
    let butterflies = 3 * (size / 2) * depth;
    count * (3 * butterflies + 8 * size)
}

/// Word products of Karatsuba's method with a schoolbook base of 32 limbs,
/// the longer factor cut into pieces of the shorter one's length.
fn packed_cost(short: usize, long: usize) -> u64 {
    let pieces = long.div_ceil(short) as u64;
    let mut limbs = short as u64;
    let mut products = 1u64;
    let mut additions = 0u64;
    while limbs >= 32 {
        additions = additions.saturating_add(products.saturating_mul(4 * limbs));
        limbs = limbs.div_ceil(2);
        products = products.saturating_mul(3);
    }
    products
        .saturating_mul(limbs * limbs)
        .saturating_add(additions)
        .saturating_mul(pieces)
}

/// Accounts for the working memory of `count` images, if it is within the
/// limits.
fn reserve(count: usize, length: usize, run: &Run) -> Option<Account<'_>> {
    let size = length.checked_next_power_of_two()?;
    if size > MAXIMUM_SIZE {
        return None;
    }
    // Two operands and the roots (two words each for half the length) while
    // an image is made, then the image itself.
    let working = 3 * count.min(run.threads().max(1));
    let bytes = ((working * size + count * length) * size_of::<u64>()) as u64;
    let limits = run.limits();
    let memory = run.engine_memory();
    if limits.memory_limit.is_some_and(|limit| bytes > limit / 4)
        || limits
            .memory_limit_engine
            .is_some_and(|limit| bytes > limit.saturating_sub(memory.current()) / 4)
    {
        return None;
    }
    memory.allocate(bytes);
    Some(Account(memory, bytes))
}

struct Account<'a>(&'a EngineMemory, u64);

impl Drop for Account<'_> {
    fn drop(&mut self) {
        self.0.release(self.1);
    }
}
