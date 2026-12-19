//! Exact splitting for series whose consecutive term ratios share a
//! dyadic numerator and have a short integer denominator factor.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::fixed::{Result, shift_right};

/// Below this range, direct fixed-grid evaluation avoids split setup.
pub(super) const BURST_THRESHOLD: u64 = 8_192;

/// On [a,b), products of term ratios are `p/(q 2^d)` and the sum relative
/// to the term at a is `sum/(q 2^d)`, where `d = (b-a) * denominator_bits`.
struct Split {
    p: Integer,
    q: Integer,
    sum: Integer,
}

fn split(
    a: u64,
    b: u64,
    p: &Integer,
    d: u64,
    factor: &impl Fn(u64) -> u64,
    run: &Run,
) -> Result<Split> {
    if b - a == 1 {
        let q = Integer::from_u64(factor(a));
        return Ok(Split {
            p: p.clone(),
            sum: q.shift_left(d),
            q,
        });
    }
    run.check()?;
    let mid = a + (b - a) / 2;
    let left = split(a, mid, p, d, factor, run)?;
    let right = split(mid, b, p, d, factor, run)?;
    let sum = left
        .sum
        .multiply(&right.q, run)?
        .shift_left((b - mid) * d)
        .add(&left.p.multiply(&right.sum, run)?);
    Ok(Split {
        p: left.p.multiply(&right.p, run)?,
        q: left.q.multiply(&right.q, run)?,
        sum,
    })
}

/// Truncate a sum of positive total, within one working unit. Each term
/// ratio is `p / (2^d factor(j))`; the leading term is `lead.0 / 2^lead.1`.
pub(super) fn sum(
    terms: u64,
    ratio: (&Integer, u64),
    lead: (&Integer, u64),
    factor: impl Fn(u64) -> u64,
    scale: u64,
    run: &Run,
) -> Result<Integer> {
    let value = split(0, terms, ratio.0, ratio.1, &factor, run)?;
    let sh = terms * ratio.1 + lead.1;
    let product = value.sum.multiply(lead.0, run)?;
    debug_assert!(!product.is_negative());
    let numerator = if sh <= scale {
        product.shift_left(scale - sh)
    } else {
        shift_right(&product, sh - scale)
    };
    Ok(numerator.divide_floor(&value.q, run)?.0)
}

/// Exact dyadic chunks of a fixed-point integer, in increasing precision.
/// After the first eight bits each prefix doubles in length. A later
/// chunk thus starts with as many zero fractional bits as it adds, and
/// needs proportionately fewer Taylor terms than the first chunk.
pub(super) struct Chunks<'a> {
    value: &'a Integer,
    scale: u64,
    width: u64,
    prefix: Integer,
}

impl<'a> Chunks<'a> {
    pub(super) fn new(value: &'a Integer, scale: u64) -> Self {
        Self {
            value,
            scale,
            width: 0,
            prefix: Integer::ZERO,
        }
    }
}

impl Iterator for Chunks<'_> {
    type Item = (Integer, u64);

    fn next(&mut self) -> Option<Self::Item> {
        while self.width < self.scale {
            let width = (2 * self.width).max(8).min(self.scale);
            let prefix = shift_right(self.value, self.scale - width);
            let part = prefix.subtract(&self.prefix.shift_left(width - self.width));
            self.width = width;
            self.prefix = prefix;
            if !part.is_zero() {
                return Some((part, width));
            }
        }
        None
    }
}
