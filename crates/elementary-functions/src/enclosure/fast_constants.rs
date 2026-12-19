//! Binary splitting for constants with small rational series ratios.
//!
//! All sums are exact up to the final fixed-point division. The omitted
//! series tail and that division together cost at most two working units.
//! Keeping a separate high-precision path leaves the extracted kernels and
//! the small-input paths unchanged.

use verin_arithmetic::{Ball, Integer};
use verin_execution::Run;

use super::balls::GUARD;
use super::fixed::{Result, quotient, shift_left, shift_right, taylor_length, to_ball};

pub(super) const THRESHOLD: u64 = 1_024;

/// On [a,b), `p/q` is the product of the ratios t_(j+1)/t_j,
/// and `sum/q` is the sum of t_j/t_a (j=a,...,b-1).
struct Split {
    p: Integer,
    q: Integer,
    sum: Integer,
}

fn split(a: u64, b: u64, ratio: &impl Fn(u64) -> (i64, u64), run: &Run) -> Result<Split> {
    if b - a == 1 {
        let (p, q) = ratio(a);
        let q = Integer::from_u64(q);
        return Ok(Split {
            p: Integer::from_i64(p),
            sum: q.clone(),
            q,
        });
    }
    run.check()?;
    let middle = a + (b - a) / 2;
    let left = split(a, middle, ratio, run)?;
    let right = split(middle, b, ratio, run)?;
    let sum = left
        .sum
        .multiply(&right.q, run)?
        .add(&left.p.multiply(&right.sum, run)?);
    Ok(Split {
        p: left.p.multiply(&right.p, run)?,
        q: left.q.multiply(&right.q, run)?,
        sum,
    })
}

fn atan_reciprocal(k: u64, quarter_bits: u64, scale: u64, run: &Run) -> Result<Integer> {
    // k^4 >= 2^quarter_bits, so the first omitted term is at most 2^-scale.
    let terms = (4 * scale).div_ceil(2 * quarter_bits);
    let s = split(
        0,
        terms,
        &|j| (-((2 * j + 1) as i64), (2 * j + 3) * k * k),
        run,
    )?;
    let denominator = s.q.multiply(&Integer::from_u64(k), run)?;
    quotient(&s.sum, &denominator, scale, run)
}

/// Machin's identity. At the finer scale the error is at most 40 units;
/// dropping eight bits adds one more unit at the requested scale.
pub(super) fn pi(scale: u64, run: &Run) -> Result<Integer> {
    let fine = scale + 8;
    let fifth = atan_reciprocal(5, 9, fine, run)?;
    let small = atan_reciprocal(239, 31, fine, run)?;
    Ok(shift_right(
        &shift_left(&fifth, 4).subtract(&shift_left(&small, 2)),
        8,
    ))
}

/// `log 2 = 2 atanh(1/3)`. For n >= 1 the tail is at most
/// `2/(2n+1) · 3^-(2n+1)/(1-1/9) < 2^-3n`.
pub(super) fn logarithm_of_two(scale: u64, run: &Run) -> Result<Integer> {
    let terms = scale.div_ceil(3);
    let s = split(0, terms, &|j| ((2 * j + 1) as i64, 9 * (2 * j + 3)), run)?;
    let denominator = s.q.multiply(&Integer::from_u64(3), run)?;
    quotient(&s.sum, &denominator, scale + 1, run)
}

/// `E = Σ 1/j!`. The first omitted term at n is at most `2^-(scale+1)`
/// and its successors shrink by at least a factor of two.
pub(super) fn euler(precision: u64, run: &Run) -> Result<Ball> {
    let scale = precision + GUARD;
    let terms = taylor_length(0, scale + 1);
    let s = split(0, terms, &|j| (1, j + 1), run)?;
    to_ball(quotient(&s.sum, &s.q, scale, run)?, 2, -(scale as i64))
}
