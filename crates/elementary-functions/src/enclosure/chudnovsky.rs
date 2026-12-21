//! High-precision π from the Chudnovsky series. The split is exact;
//! the tail, square root and final quotient have separate bounds.

use verin_arithmetic::{ArithmeticError, Integer};
use verin_execution::Run;

use super::fixed::{Result, shift_right};
use super::series_multiply::multiply;

const A: u64 = 13_591_409;
const B: u64 = 545_140_134;
const CUBE_OVER_24: u64 = 10_939_058_860_032_000;

struct Split {
    p: Integer,
    // Denominator q · 2^shift. Keeping the power of two implicit
    // shortens products in the split without changing the sum.
    q: Integer,
    shift: u64,
    sum: Integer,
}

fn split<const PRODUCT: bool>(a: u64, b: u64, run: &Run) -> Result<Split> {
    if b - a == 1 {
        if a == 0 {
            return Ok(Split {
                p: Integer::ONE,
                q: Integer::ONE,
                shift: 0,
                sum: Integer::from_u64(A),
            });
        }
        let p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1);
        // The term cap keeps the full denominator below 2^108. Reduce
        // the leaf ratio before any multiprecision products are needed.
        let q = u128::from(a).pow(3) * u128::from(CUBE_OVER_24);
        let shift = q.trailing_zeros();
        let q = q >> shift;
        let (mut common, mut rest) = (p, (q % u128::from(p)) as u64);
        while rest != 0 {
            (common, rest) = (rest, common % rest);
        }
        let p = Integer::from_u64(p / common);
        let q = Integer::from_i128((q / u128::from(common)) as i128);
        let sum = p.multiply(&Integer::from_u64(A + B * a), run)?;
        return Ok(Split {
            p: if PRODUCT { p } else { Integer::ZERO },
            q,
            shift: u64::from(shift),
            sum: if a.is_multiple_of(2) {
                sum
            } else {
                sum.negate()
            },
        });
    }
    run.check()?;
    let middle = a + (b - a) / 2;
    let left = split::<true>(a, middle, run)?;
    let right = split::<PRODUCT>(middle, b, run)?;
    let sum = multiply(&left.sum, &right.q, run)?
        .shift_left(right.shift)
        .add(&multiply(&left.p, &right.sum, run)?);
    Ok(Split {
        p: if PRODUCT {
            multiply(&left.p, &right.p, run)?
        } else {
            Integer::ZERO
        },
        q: multiply(&left.q, &right.q, run)?,
        shift: left.shift + right.shift,
        sum,
    })
}

/// Return `pi * 2^scale` within two units, for the constant cache.
pub(super) fn pi(scale: u64, run: &Run) -> Result<Integer> {
    // π = 426880 sqrt(10005) / S, with S the alternating Chudnovsky sum.
    // Consecutive factorial coefficients have absolute ratio < 72/(640320³/24)
    // < 2^-47. The linear factor grows by < 2^6 per step, so the terms
    // decrease; the alternating tail is bounded by its first term. Charge
    // the linear weight only at the first omitted term, where A+B*n < 2^48
    // for n <= 2^18. The term is therefore less than 2^(48-47*n).
    const GUARD: u64 = 8;
    let work = scale + GUARD;
    let terms = (work + 48).div_ceil(47);
    // This is far above the supported enclosure precisions. It keeps the
    // cubic leaf factors and linear weights within words.
    if terms > 1 << 18 {
        return Err(ArithmeticError::NotDetermined);
    }
    let s = split::<false>(0, terms, run)?;
    let word = 10_005u64;
    let (root, _) = super::fast_root::enclose_shifted(
        word,
        2 * work,
        2 * work + u64::from(word.ilog2() + 1),
        run,
    )?;
    // Divide the split first, then multiply by the scaled root. This
    // avoids forming a double-width numerator just to discard its low
    // half inside the quotient. Keep enough extra bits to absorb the
    // quotient's error after multiplication by 426880*sqrt(10005).
    const EXTRA: u64 = 32;
    let factor = super::fast_quotient::approximate(&s.q, &s.sum, s.shift + work + EXTRA, run)?;
    let root = root.multiply(&Integer::from_u64(426_880), run)?;
    let value = root.multiply_wide_high(&factor, work + EXTRA, run)?;
    // The midpoint root error contributes <1 working cell, as does the
    // alternating tail. The quotient contributes <2*2^26/2^EXTRA
    // cells, and the product <2. Dropping GUARD bits keeps the total
    // error below two cells at the requested scale.
    Ok(shift_right(&value, GUARD))
}
