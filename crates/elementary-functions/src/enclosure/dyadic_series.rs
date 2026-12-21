//! Exact splitting for series whose consecutive term ratios share a
//! dyadic numerator and have a short integer denominator factor.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::fixed::{Result, shift_right};

/// Below this range, direct fixed-grid evaluation avoids split setup.
pub(super) const BURST_THRESHOLD: u64 = 8_192;

/// On [a,b), the product of term ratios is p/(q 2^d), and each
/// weighted sum relative to the term at a has denominator q 2^(d - step),
/// where step is the fixed power of two in a ratio. A sum without an
/// outgoing product does not include the last term's outgoing ratio.
struct Split<const N: usize> {
    p: Integer,
    q: Integer,
    sums: [Integer; N],
}

struct Series<'a, F> {
    numerator: &'a Integer,
    denominator_bits: u64,
    factors: F,
}

impl<F> Series<'_, F> {
    fn split<const N: usize, const PRODUCT: bool>(
        &self,
        a: u64,
        b: u64,
        run: &Run,
    ) -> Result<Split<N>>
    where
        F: Fn(u64) -> (u64, [u64; N]),
    {
        if b - a == 1 {
            let (factor, weights) = (self.factors)(a);
            let factor = if PRODUCT { factor } else { 1 };
            let q = Integer::from_u64(factor);
            let sums = weights.map(|w| Integer::from_u64(factor * w));
            return Ok(Split {
                p: if PRODUCT {
                    self.numerator.clone()
                } else {
                    Integer::ZERO
                },
                q,
                sums,
            });
        }
        run.check()?;
        let mid = a + (b - a) / 2;
        // p is needed to extend a split as a left child, but at the
        // root and down its right spine only the sums and q are used.
        let left = self.split::<N, true>(a, mid, run)?;
        let right = self.split::<N, PRODUCT>(mid, b, run)?;
        let product = |rhs: &Integer| {
            if left.p.bit_length() >= 2_048 && rhs.bit_length() >= 2_048 {
                left.p.multiply_wide(rhs, run)
            } else {
                left.p.multiply(rhs, run)
            }
        };
        let mut sums = std::array::from_fn(|_| Integer::ZERO);
        for (i, sum) in sums.iter_mut().enumerate() {
            *sum = left.sums[i]
                .multiply(&right.q, run)?
                .shift_left((b - mid) * self.denominator_bits)
                .add(&product(&right.sums[i])?);
        }
        Ok(Split {
            p: if PRODUCT {
                product(&right.p)?
            } else {
                Integer::ZERO
            },
            q: left.q.multiply(&right.q, run)?,
            sums,
        })
    }
}

/// Truncate each weighted sum toward zero, within one working unit.
/// The ratio of successive base terms is p/(2^d factor(j)); a term's
/// weight and a sum's leading scale can differ without duplicating the
/// products and denominator used in all the series.
pub(super) fn sums<const N: usize>(
    range: std::ops::Range<u64>,
    ratio: (&Integer, u64),
    leads: [(&Integer, u64); N],
    factors: impl Fn(u64) -> (u64, [u64; N]),
    scale: u64,
    run: &Run,
) -> Result<[Integer; N]> {
    sums_with_quotient(range, ratio, leads, factors, scale, run, |n, d, run| {
        Ok(n.divide_floor(d, run)?.0)
    })
}

fn sums_with_quotient<const N: usize>(
    range: std::ops::Range<u64>,
    ratio: (&Integer, u64),
    leads: [(&Integer, u64); N],
    factors: impl Fn(u64) -> (u64, [u64; N]),
    scale: u64,
    run: &Run,
    quotient: impl Fn(&Integer, &Integer, &Run) -> Result<Integer>,
) -> Result<[Integer; N]> {
    let series = Series {
        numerator: ratio.0,
        denominator_bits: ratio.1,
        factors,
    };
    if range.is_empty() {
        return Ok(std::array::from_fn(|_| Integer::ZERO));
    }
    let length = range.end - range.start;
    let value = series.split::<N, false>(range.start, range.end, run)?;
    let mut sums = std::array::from_fn(|_| Integer::ZERO);
    for ((sum, numerator), (lead, shift)) in sums.iter_mut().zip(value.sums).zip(leads) {
        let sh = (length - 1) * ratio.1 + shift;
        let product = numerator.multiply(lead, run)?;
        let numerator = if sh <= scale {
            product.shift_left(scale - sh)
        } else {
            shift_right(&product, sh - scale)
        };
        *sum = if numerator.is_negative() {
            quotient(&numerator.negate(), &value.q, run)?.negate()
        } else {
            quotient(&numerator, &value.q, run)?
        };
    }
    Ok(sums)
}

pub(super) fn sum(
    range: std::ops::Range<u64>,
    ratio: (&Integer, u64),
    lead: (&Integer, u64),
    factor: impl Fn(u64) -> u64,
    scale: u64,
    run: &Run,
) -> Result<Integer> {
    let [sum] = sums(range, ratio, [lead], |j| (factor(j), [1]), scale, run)?;
    Ok(sum)
}

/// Evaluate a single sum within three working units: the right shift
/// costs less than one unit before division, and the estimate costs two.
pub(super) fn bounded_sum(
    range: std::ops::Range<u64>,
    ratio: (&Integer, u64),
    lead: (&Integer, u64),
    factor: impl Fn(u64) -> u64,
    scale: u64,
    run: &Run,
) -> Result<Integer> {
    let [sum] = sums_with_quotient(
        range,
        ratio,
        [lead],
        |j| (factor(j), [1]),
        scale,
        run,
        |n, d, run| {
            // The reciprocal grows to the quotient's width; a much
            // shorter divisor is cheaper to divide into the dividend.
            if n.bit_length() <= d.bit_length().saturating_mul(4) {
                super::fast_quotient::approximate(n, d, 0, run)
            } else {
                Ok(n.divide_floor(d, run)?.0)
            }
        },
    )?;
    Ok(sum)
}

/// Exact dyadic chunks of a fixed-point integer, in increasing precision.
/// Each prefix roughly doubles after the first chunk. Later chunks need
/// fewer Taylor terms because they start with many zero fractional bits.
pub(super) struct Chunks<'a> {
    value: &'a Integer,
    scale: u64,
    width: u64,
    prefix: Integer,
    aligned: bool,
}

impl<'a> Chunks<'a> {
    pub(super) fn new(value: &'a Integer, scale: u64) -> Self {
        Self {
            value,
            scale,
            width: 0,
            prefix: Integer::ZERO,
            aligned: false,
        }
    }

    /// Work back from the final grid so the last step is a full lift.
    /// The first prefix has 8–14 bits (unless the entire grid is shorter).
    pub(super) fn aligned(mut self) -> Self {
        self.aligned = true;
        self
    }
}

impl Iterator for Chunks<'_> {
    type Item = (Integer, u64);

    fn next(&mut self) -> Option<Self::Item> {
        while self.width < self.scale {
            let width = if self.aligned {
                let mut candidate = self.scale;
                while candidate.div_ceil(2) > self.width.max(7) {
                    candidate = candidate.div_ceil(2);
                }
                candidate
            } else {
                (2 * self.width).max(8).min(self.scale)
            };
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
