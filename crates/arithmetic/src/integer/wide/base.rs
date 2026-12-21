//! Portable limb kernels for wide integer operations outside the proof model.

use verin_execution::{Interrupt, Run};

use crate::magnitude::{add, compare, subtract, trim, zeroed};

const KARATSUBA: usize = 72;
const KARATSUBA_SQUARE: usize = 84;

fn significant(mut a: &[u64]) -> &[u64] {
    while let Some((0, rest)) = a.split_last() {
        a = rest;
    }
    a
}

pub(super) fn add_at(out: &mut [u64], offset: usize, addend: &[u64]) {
    let (window, tail) = out[offset..].split_at_mut(addend.len());
    let mut carry = 0;
    for (dst, &value) in window.iter_mut().zip(addend) {
        let sum = u128::from(*dst) + u128::from(value) + carry;
        *dst = sum as u64;
        carry = sum >> 64;
    }
    for word in tail {
        if carry == 0 {
            return;
        }
        let sum = u128::from(*word) + carry;
        *word = sum as u64;
        carry = sum >> 64;
    }
    debug_assert_eq!(carry, 0);
}

#[inline(always)]
fn accumulate(out: &mut u64, word: u64, factor: u128, carry: u128) -> u128 {
    let product = u128::from(word) * factor + u128::from(*out) + carry;
    *out = product as u64;
    product >> 64
}

fn row(dst: &mut [u64], a: &[u64], factor: u64) -> u64 {
    let factor = u128::from(factor);
    let mut carry = 0;
    let (dst, tail_dst) = dst.as_chunks_mut::<4>();
    let (a, tail_a) = a.as_chunks::<4>();
    for ([d0, d1, d2, d3], &[a0, a1, a2, a3]) in dst.iter_mut().zip(a) {
        carry = accumulate(d0, a0, factor, carry);
        carry = accumulate(d1, a1, factor, carry);
        carry = accumulate(d2, a2, factor, carry);
        carry = accumulate(d3, a3, factor, carry);
    }
    for (dst, &x) in tail_dst.iter_mut().zip(tail_a) {
        carry = accumulate(dst, x, factor, carry);
    }
    carry as u64
}

pub(super) fn multiply(a: &[u64], b: &[u64], run: &Run) -> Result<Vec<u64>, Interrupt> {
    let a = significant(a);
    let b = significant(b);
    if a.len() < b.len() {
        return multiply(b, a, run);
    }
    if b.is_empty() {
        return Ok(Vec::new());
    }
    if b.len() == 1 {
        return Ok(crate::magnitude::multiply_limb(a, b[0]));
    }
    run.check()?;
    let mut out = zeroed(a.len() + b.len());
    if b.len() < KARATSUBA {
        let rows_per_check = 1 + 16384 / a.len();
        for (block, rows) in b.chunks(rows_per_check).enumerate() {
            run.check()?;
            for (i, &factor) in rows.iter().enumerate() {
                let i = block * rows_per_check + i;
                out[i + a.len()] = row(&mut out[i..i + a.len()], a, factor);
            }
        }
    } else if b.len() <= a.len() / 2 {
        for (i, x) in a.chunks(b.len()).enumerate() {
            add_at(&mut out, i * b.len(), &multiply(x, b, run)?);
        }
    } else {
        let half = a.len() / 2;
        let (al, ah) = a.split_at(half);
        let (bl, bh) = b.split_at(half);
        let lo = multiply(al, bl, run)?;
        let hi = multiply(ah, bh, run)?;
        let (ad, aneg) = difference(al, ah);
        let (bd, bneg) = difference(bl, bh);
        let diff = multiply(&ad, &bd, run)?;
        let edges = add(&lo, &hi);
        let middle = if aneg == bneg {
            subtract(&edges, &diff)
        } else {
            add(&edges, &diff)
        };
        out[..lo.len()].copy_from_slice(&lo);
        out[2 * half..2 * half + hi.len()].copy_from_slice(&hi);
        add_at(&mut out, half, &middle);
    }
    trim(&mut out);
    Ok(out)
}

fn difference(a: &[u64], b: &[u64]) -> (Vec<u64>, bool) {
    let a = significant(a);
    let b = significant(b);
    if compare(a, b).is_lt() {
        (subtract(b, a), true)
    } else {
        (subtract(a, b), false)
    }
}

pub(super) fn square(a: &[u64], run: &Run) -> Result<Vec<u64>, Interrupt> {
    let a = significant(a);
    if a.is_empty() {
        return Ok(Vec::new());
    }
    run.check()?;
    let mut out = zeroed(2 * a.len());
    if a.len() < KARATSUBA_SQUARE {
        for (i, &factor) in a.iter().enumerate() {
            let end = i + a.len();
            out[end] = row(&mut out[2 * i + 1..end], &a[i + 1..], factor);
        }
        // Double the off-diagonal terms and add the squares in the same
        // pass. The doubling and the diagonal addition have separate carries.
        let mut cross = 0;
        let mut carry = false;
        for (pair, &x) in out.as_chunks_mut::<2>().0.iter_mut().zip(a) {
            let [lo, hi] = *pair;
            let doubled =
                (u128::from((hi << 1) | (lo >> 63)) << 64) | u128::from((lo << 1) | cross);
            cross = hi >> 63;
            let product = u128::from(x) * u128::from(x);
            let (sum, next) = doubled.carrying_add(product, carry);
            *pair = [sum as u64, (sum >> 64) as u64];
            carry = next;
        }
        debug_assert!(cross == 0 && !carry);
    } else {
        let half = a.len() / 2;
        let (l, h) = a.split_at(half);
        let lo = square(l, run)?;
        let hi = square(h, run)?;
        let (d, _) = difference(l, h);
        let diff = square(&d, run)?;
        let middle = subtract(&add(&lo, &hi), &diff);
        out[..lo.len()].copy_from_slice(&lo);
        out[2 * half..2 * half + hi.len()].copy_from_slice(&hi);
        add_at(&mut out, half, &middle);
    }
    trim(&mut out);
    Ok(out)
}
