//! Binary splitting for constants with small rational series ratios.
//!
//! Exact split blocks are converted to fixed-point on a grid chosen by
//! the caller. The error bounds include these conversions and the series
//! tail. The extracted kernels and the small-input paths are separate.

use verin_arithmetic::{Ball, Integer};
use verin_execution::Run;

use super::balls::GUARD;
use super::fast_quotient::quotient;
use super::fixed::{Result, shift_right, taylor_length, to_ball};
use super::series_multiply::multiply as wide_product;

pub(super) const THRESHOLD: u64 = 1_024;

// Specialize the small split so it does not test limb widths at every node.
const WIDE_SERIES_BITS: u64 = 8_192;
// A single exact split accumulates a denominator much wider than the
// output grid; use the blocked split before its final quotient dominates.
const ODD_BLOCK_BITS: u64 = 16_384;

/// On [a,b), `p/q` is the product of the ratios t_(j+1)/t_j,
/// and `sum/q` is the sum of t_j/t_a (j=a,...,b-1).
struct Split {
    p: Integer,
    q: Integer,
    sum: Integer,
}

fn product<const WIDE: bool>(a: &Integer, b: &Integer, run: &Run) -> Result<Integer> {
    if WIDE {
        wide_product(a, b, run)
    } else {
        Ok(a.multiply(b, run)?)
    }
}

fn split<const PRODUCT: bool, const WIDE: bool>(
    a: u64,
    b: u64,
    ratio: &impl Fn(u64) -> (i64, u64),
    run: &Run,
) -> Result<Split> {
    if b - a == 1 {
        let (p, q) = ratio(a);
        let q = Integer::from_u64(q);
        return Ok(Split {
            p: if PRODUCT {
                Integer::from_i64(p)
            } else {
                Integer::ZERO
            },
            sum: q.clone(),
            q,
        });
    }
    run.check()?;
    let middle = a + (b - a) / 2;
    // Only the left product extends the sum. If the caller needs
    // just the sum, omit the unused product down the right spine.
    let left = split::<true, WIDE>(a, middle, ratio, run)?;
    let right = split::<PRODUCT, WIDE>(middle, b, ratio, run)?;
    let sum =
        product::<WIDE>(&left.sum, &right.q, run)?.add(&product::<WIDE>(&left.p, &right.sum, run)?);
    Ok(Split {
        p: if PRODUCT {
            product::<WIDE>(&left.p, &right.p, run)?
        } else {
            Integer::ZERO
        },
        q: product::<WIDE>(&left.q, &right.q, run)?,
        sum,
    })
}

fn series(terms: u64, scale: u64, ratio: impl Fn(u64) -> (i64, u64), run: &Run) -> Result<Split> {
    if scale >= WIDE_SERIES_BITS {
        split::<false, true>(0, terms, &ratio, run)
    } else {
        split::<false, false>(0, terms, &ratio, run)
    }
}

/// Split a finite sum with exact short ratios and initial term `p/q`.
/// The midpoint is within two working units of the sum; the caller
/// bounds the omitted terms separately.
pub(super) fn short_series(
    terms: u64,
    scale: u64,
    p: u64,
    q: u64,
    ratio: impl Fn(u64) -> (i64, u64),
    run: &Run,
) -> Result<Integer> {
    let s = series(terms, scale, ratio, run)?;
    let numerator = s.sum.abs().multiply(&Integer::from_u64(p), run)?;
    let denominator = s.q.multiply(&Integer::from_u64(q), run)?;
    let value = super::fast_quotient::approximate(&numerator, &denominator, scale, run)?;
    Ok(if s.sum.is_negative() {
        value.negate()
    } else {
        value
    })
}

/// Evaluate atan or atanh at a short positive ratio p/q <= 1/2, without
/// rounding the input onto the working grid. Each split holds exact
/// term products; at wide scales recombine rounded blocks. Four units
/// cover the arithmetic and the geometric majorant of either tail.
pub(super) fn short_odd_ratio(
    p: u64,
    q: u64,
    scale: u64,
    alternating: bool,
    run: &Run,
) -> Result<Integer> {
    debug_assert!(0 < p && 2 * p <= q && q <= 65_535);
    // Bound p/q <= 2^(-decay/8), using an exact eighth power.
    let decay = (u128::from(q).pow(8) / u128::from(p).pow(8)).ilog2() as u64;
    let terms = (8 * (scale + 1)).div_ceil(2 * decay);
    let signed_square = (p * p) as i64 * if alternating { -1 } else { 1 };
    if scale >= ODD_BLOCK_BITS {
        return blocked_odd_ratio(p, q, scale, decay, signed_square, run);
    }
    let s = series(
        terms,
        scale,
        |j| (signed_square * (2 * j + 1) as i64, (2 * j + 3) * q * q),
        run,
    )?;
    quotient(
        &s.sum.multiply(&Integer::from_u64(p), run)?,
        &s.q.multiply(&Integer::from_u64(q), run)?,
        scale,
        run,
    )
}

/// For reciprocal inputs, split the odd denominators separately from
/// the common geometric ratio. Equal-size subtrees reuse the same power
/// of q² instead of multiplying q² into every term ratio.
struct ReciprocalOdd {
    q_square: u64,
    negative: bool,
    powers: std::collections::BTreeMap<u64, Integer>,
}

impl ReciprocalOdd {
    fn power(&mut self, length: u64, run: &Run) -> Result<&Integer> {
        use std::collections::btree_map::Entry;
        Ok(match self.powers.entry(length) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                entry.insert(Integer::from_u64(self.q_square).power(length as u32, run)?)
            }
        })
    }

    /// On [a,b), sum (±1/q²)^(j-a)/(2j+1). Return a numerator,
    /// the product of the odd factors, and leave q^(2*(b-a-1)) implicit.
    fn split(&mut self, a: u64, b: u64, run: &Run) -> Result<(Integer, Integer)> {
        let count = b - a;
        let odd_bits = u64::from((2 * b - 1).ilog2() + 1);
        let square_bits = u64::from(self.q_square.ilog2() + 1);
        if count * odd_bits + (count - 1) * square_bits <= 125 {
            // With D the product of the odd factors already visited, the
            // scaled numerator's next term is ±D. Rescale the previous
            // terms by (2j+1) q². The relative sum is bounded by 4/3,
            // so the numerator and its intermediates fit in i128.
            let mut numerator = 0i128;
            let mut odd = 1i128;
            let square = i128::from(self.q_square);
            for j in a..b {
                let factor = i128::from(2 * j + 1);
                let term = if self.negative && !(j - a).is_multiple_of(2) {
                    -odd
                } else {
                    odd
                };
                numerator = numerator * factor * square + term;
                odd *= factor;
            }
            return Ok((Integer::from_i128(numerator), Integer::from_i128(odd)));
        }
        run.check()?;
        let mid = a + (b - a) / 2;
        let (l, ql) = self.split(a, mid, run)?;
        let (r, qr) = self.split(mid, b, run)?;
        let left = wide_product(&wide_product(&l, &qr, run)?, self.power(b - mid, run)?, run)?;
        let right = wide_product(&r, &ql, run)?;
        let sum = if self.negative && !(mid - a).is_multiple_of(2) {
            left.subtract(&right)
        } else {
            left.add(&right)
        };
        Ok((sum, wide_product(&ql, &qr, run)?))
    }
}

/// Split short-ratio series in blocks, rounding on a coarser grid as
/// the geometric prefactor shrinks. Combine from the last block back.
fn blocked_odd_ratio(
    p: u64,
    q: u64,
    scale: u64,
    decay: u64,
    signed_square: i64,
    run: &Run,
) -> Result<Integer> {
    use super::fast_quotient::approximate;

    let fine = scale + 8;
    let terms = (8 * (fine + 1)).div_ceil(2 * decay);
    let block = terms.div_ceil(10);
    let p_power = Integer::from_u64(p * p).power(block as u32, run)?;
    let q_power = Integer::from_u64(q * q).power(block as u32, run)?;
    // Adjacent blocks have the same geometric multiplier. Evaluate it
    // once at the finest grid, with the largest inter-block shift folded in.
    let block_shift = (block * decay).div_ceil(4);
    let multiplier = approximate(&p_power, &q_power, fine + 8 + block_shift, run)?;
    let mut tail = Integer::ZERO;
    let mut previous_width = 0;
    let ratio = |j| (signed_square * (2 * j + 1) as i64, (2 * j + 3) * q * q);
    let mut reciprocal = ReciprocalOdd {
        q_square: q * q,
        negative: signed_square < 0,
        powers: Default::default(),
    };
    for i in (0..terms.div_ceil(block)).rev() {
        let a = i * block;
        let b = (a + block).min(terms);
        let width = fine - a * decay / 4;
        let (numerator, denominator) = if p == 1 {
            let (sum, odd) = reciprocal.split(a, b, run)?;
            let geometric = reciprocal.power(b - a - 1, run)?;
            (
                sum,
                wide_product(&odd, geometric, run)?.multiply(&Integer::from_u64(q), run)?,
            )
        } else {
            let s = split::<false, true>(a, b, &ratio, run)?;
            (
                s.sum.multiply(&Integer::from_u64(p), run)?,
                s.q.multiply(&Integer::from_u64(q * (2 * a + 1)), run)?,
            )
        };
        let lead = approximate(&numerator, &denominator, width, run)?;
        tail = if tail.is_zero() {
            lead
        } else {
            // Keep eight guard bits beyond the maximum of the previous
            // grid width and eight. Truncating the stored multiplier costs
            // at most three units on that grid. The normalized exact tail
            // is at most 2/3; earlier local errors contribute at most
            // 80 cells (each at most four cells with amplification < 2).
            // Thus the multiplier error here is < 1 cell, and the final
            // shift adds < 1 more, as for the original inter-block division.
            let keep = previous_width.max(8);
            let prefix = shift_right(&multiplier, fine - keep);
            let shift = keep + 8 + block_shift - (width - previous_width);
            let scaled = shift_right(&wide_product(&tail, &prefix, run)?, shift);
            if signed_square < 0 && !block.is_multiple_of(2) {
                lead.subtract(&scaled)
            } else {
                lead.add(&scaled)
            }
        };
        previous_width = width;
    }
    // Each of the at most 20 approximations costs <=2 units on its local grid.
    // The exact prefactor (p/q)^(2a) <= 2^(-a*decay/4) pays for the
    // coarser grid. The total error including the tail is < 256 fine units.
    Ok(shift_right(&tail, 8))
}

/// Split sum of (-2^-d)^j/(2j+1) on [a,b), relative to the
/// initial geometric power. The odd denominator is returned separately
/// from the shift d*(b-a-1). Alternating sums here are positive.
fn reciprocal_square_split(a: u64, b: u64, d: u64, run: &Run) -> Result<(Integer, Integer)> {
    let j = 2 * a + 1;
    match b - a {
        1 => return Ok((Integer::ONE, Integer::from_u64(j))),
        2 => {
            // j < 2^21 and d <= 10 on this path.
            let next = j + 2;
            return Ok((
                Integer::from_u64((next << d) - j),
                Integer::from_u64(j * next),
            ));
        }
        _ => {}
    }
    run.check()?;
    let mid = a + (b - a) / 2;
    let (left, ql) = reciprocal_square_split(a, mid, d, run)?;
    let (right, qr) = reciprocal_square_split(mid, b, d, run)?;
    let l = wide_product(&left, &qr, run)?.shift_left(d * (b - mid));
    let r = wide_product(&right, &ql, run)?;
    let sum = if (mid - a).is_multiple_of(2) {
        l.add(&r)
    } else {
        l.subtract(&r)
    };
    Ok((sum, wide_product(&ql, &qr, run)?))
}

/// F(2^-d), with F(u) = atan(sqrt(u))/sqrt(u). The first omitted
/// alternating term costs at most one unit. Limit the product and
/// denominator sizes by splitting the series into blocks; later blocks
/// also need fewer quotient bits.
pub(super) fn reciprocal_square_atan(d: u64, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    let terms = scale.div_ceil(d);
    let block = terms.div_ceil(12);
    let mut result = Integer::ZERO;
    for a in (0..terms).step_by(block as usize) {
        let b = (a + block).min(terms);
        let (sum, denominator) = reciprocal_square_split(a, b, d, run)?;
        let part = super::fast_quotient::approximate(&sum, &denominator, scale - d * (b - 1), run)?;
        result = if a.is_multiple_of(2) {
            result.add(&part)
        } else {
            result.subtract(&part)
        };
    }
    Ok((result, 2 * terms.div_ceil(block) + 1))
}

/// `log 2 = 2 atanh(1/3)`. For n >= 1 the tail is at most
/// `2/(2n+1) · 3^-(2n+1)/(1-1/9) < 2^-3n`.
pub(super) fn logarithm_of_two(scale: u64, run: &Run) -> Result<Integer> {
    if scale >= ODD_BLOCK_BITS {
        // Keep four bits after the factor of two. The short-ratio bound
        // of four fine units and the final shift cost <2 units here.
        let value = short_odd_ratio(1, 3, scale + 5, false, run)?;
        return Ok(shift_right(&value, 4));
    }
    let terms = scale.div_ceil(3);
    let s = series(terms, scale, |j| ((2 * j + 1) as i64, 9 * (2 * j + 3)), run)?;
    let denominator = s.q.multiply(&Integer::from_u64(3), run)?;
    quotient(&s.sum, &denominator, scale + 1, run)
}

/// Exact factorial sum on [a,b), relative to 1/a!, over the
/// common denominator b!/a!. Store its odd part and shift separately.
/// The outgoing product's numerator is one, so concatenating adds the
/// right numerator without a product.
fn factorial_sum(a: u64, b: u64, run: &Run) -> Result<(Integer, Integer, u64)> {
    run.check()?;
    if (b - a) * u64::from(b.ilog2() + 1) <= 125 {
        // The product is below 2^125, and the relative sum is < 3.
        let (mut q, mut sum) = (1i128, 0i128);
        for j in a + 1..=b {
            q *= i128::from(j);
            sum = (sum + 1) * i128::from(j);
        }
        let shift = q.trailing_zeros();
        return Ok((
            Integer::from_i128(sum),
            Integer::from_i128(q >> shift),
            u64::from(shift),
        ));
    }
    let middle = a + (b - a) / 2;
    let (left, left_q, ls) = factorial_sum(a, middle, run)?;
    let (right, right_q, rs) = factorial_sum(middle, b, run)?;
    Ok((
        wide_product(&left, &right_q, run)?
            .shift_left(rs)
            .add(&right),
        wide_product(&left_q, &right_q, run)?,
        ls + rs,
    ))
}

/// `E = Σ 1/j!`. The first omitted term at n is at most `2^-(scale+1)`
/// and its successors shrink by at least a factor of two.
pub(super) fn euler(precision: u64, run: &Run) -> Result<Ball> {
    let scale = precision + GUARD;
    // Lower-bound log2(n!) in batches instead of dropping the fractional
    // logarithm of every individual factor. Each batch fits in a word pair.
    let (mut n, mut log) = (0u64, 0u64);
    while log <= scale && n + 6 <= 1 << 20 {
        run.check()?;
        let block: u128 = (n + 1..=n + 6).map(u128::from).product();
        log += u64::from(block.ilog2());
        n += 6;
    }
    // A two-cell quotient estimate and the omitted tail cost <=3 cells.
    let value = if log > scale {
        let (sum, odd, shift) = factorial_sum(0, n, run)?;
        let grid = scale.saturating_sub(shift);
        // Moving a denominator power of two into the grid is exact when
        // scale >= shift. For smaller grids keep it in the divisor.
        let divisor = odd.shift_left(shift.saturating_sub(scale));
        super::fast_quotient::approximate(&sum, &divisor, grid, run)?
    } else {
        let terms = taylor_length(0, scale + 1);
        let s = series(terms, scale, |j| (1, j + 1), run)?;
        super::fast_quotient::approximate(&s.sum, &s.q, scale, run)?
    };
    to_ball(value, 3, -(scale as i64))
}
