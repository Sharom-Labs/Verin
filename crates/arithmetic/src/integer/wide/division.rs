//! Exact block division. Unlike a reciprocal estimate this computes the
//! remainder as part of the division, which square-root lifts also need.

use verin_execution::Run;

use crate::ArithmeticError;

use super::Integer;

type DivRem = Result<(Integer, Integer), ArithmeticError>;

const BASE_LIMBS: usize = 64;

pub(super) fn divide(n: &Integer, d: &Integer, run: &Run) -> DivRem {
    let d_bits = d.bit_length();
    let n_bits = n.bit_length();
    let d_words = d_bits.div_ceil(64) as usize;
    let n_words = n_bits.div_ceil(64) as usize;
    if d_words < BASE_LIMBS * 2
        || n_words.saturating_sub(d_words) < BASE_LIMBS
        || n.is_negative()
        || d.is_negative()
        || Integer::prefers_native_product(d_words, n_words, run)
    {
        return n.divide_floor(d, run);
    }
    run.check()?;
    // Pad only enough for even splits down to the base case. Shifting
    // both operands also normalizes the leading divisor limb.
    let multiple = (d_words / BASE_LIMBS).next_power_of_two();
    let width = d_words.next_multiple_of(multiple);
    let shift = 64 * width as u64 - d_bits;
    let d = d.shift_left(shift);
    let n = n.shift_left(shift);
    let mut rem = Integer::ZERO;
    let words = n.magnitude_limbs();
    let mut quotient = vec![0; width * words.len().div_ceil(width)];
    // Split from the low end; only the first processed block can be short.
    for (part, out) in words
        .chunks(width)
        .zip(quotient.chunks_exact_mut(width))
        .rev()
    {
        let dividend = append_words(&rem, part, width);
        let (q, r) = divide_2_by_1(&dividend, &d, width, run)?;
        let mut word = [0];
        let q = q.words(&mut word);
        out[..q.len()].copy_from_slice(q);
        rem = r;
    }
    Ok((
        Integer::from_sign_and_limbs(false, quotient),
        super::shr(&rem, shift),
    ))
}

fn append(hi: &Integer, lo: &Integer, width: usize) -> Integer {
    append_words(hi, lo.words(&mut [0]), width)
}

fn append_words(hi: &Integer, lo: &[u64], width: usize) -> Integer {
    if hi.is_zero() {
        return Integer::from_sign_and_limbs(false, lo.to_vec());
    }
    let mut word = [0];
    let hi = hi.words(&mut word);
    let mut limbs = Vec::with_capacity(width + hi.len());
    limbs.extend_from_slice(lo);
    limbs.resize(width, 0);
    limbs.extend_from_slice(hi);
    Integer::from_sign_and_limbs(false, limbs)
}

fn split(x: &Integer, width: usize) -> (Integer, Integer) {
    let mut word = [0];
    let limbs = x.words(&mut word);
    let (lo, hi) = limbs.split_at(width.min(limbs.len()));
    (
        Integer::from_sign_and_limbs(false, hi.to_vec()),
        Integer::from_sign_and_limbs(false, lo.to_vec()),
    )
}

/// Given d < B^2 and x < d*B^2 with B=2^(width/2 limbs), return q < B^2.
fn divide_2_by_1(x: &Integer, d: &Integer, width: usize, run: &Run) -> DivRem {
    if x < d {
        return Ok((Integer::ZERO, x.clone()));
    }
    if width <= BASE_LIMBS || !width.is_multiple_of(2) {
        return x.divide_floor(d, run);
    }
    run.check()?;
    let half = width / 2;
    let (d_hi, d_lo) = split(d, half);
    let (hi, low) = split(x, half);
    let (top_pair, middle) = split(&hi, half);
    let (q_hi, rem) = divide_3_by_2(&top_pair, &middle, &d_hi, &d_lo, d, half, run)?;
    let (q_lo, rem) = divide_3_by_2(&rem, &low, &d_hi, &d_lo, d, half, run)?;
    Ok((append(&q_hi, &q_lo, half), rem))
}

/// The omitted low digit of d can make the high-digit quotient too
/// large, but by at most two since d_hi >= B/2 and the quotient < B.
fn divide_3_by_2(
    hi: &Integer,
    low: &Integer,
    d_hi: &Integer,
    d_lo: &Integer,
    d: &Integer,
    width: usize,
    run: &Run,
) -> DivRem {
    let boundary = d_hi.shift_left(64 * width as u64);
    let (mut q, top_rem) = if hi < &boundary {
        divide_2_by_1(hi, d_hi, width, run)?
    } else {
        let q = Integer::from_sign_and_limbs(false, vec![u64::MAX; width]);
        let rem = hi.subtract(&boundary).add(d_hi);
        (q, rem)
    };
    let mut rem = append(&top_rem, low, width).subtract(&q.multiply_wide(d_lo, run)?);
    while rem.is_negative() {
        rem = rem.add(d);
        q = q.subtract(&Integer::ONE);
    }
    Ok((q, rem))
}
