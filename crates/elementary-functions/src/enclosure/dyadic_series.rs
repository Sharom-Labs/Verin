//! Exact splitting for series whose consecutive term ratios share a
//! dyadic numerator and have a short integer denominator factor.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::fixed::{Result, shift_right};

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
