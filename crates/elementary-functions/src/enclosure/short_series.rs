//! Stack-only Taylor sums for short dyadic points with |x| <= 2.
//! Other inputs keep the ordinary ball kernels, including their range
//! reduction, branch handling and treatment of nonzero input radii.

use verin_arithmetic::{Ball, Integer};
use verin_execution::Run;

use super::fixed::{Result, to_ball};

/// Even and odd Taylor sums, optionally with alternating signs within each.
/// This is (cosh, sinh) when positive, and (cos, sin) when alternating.
pub(super) fn pair(
    x: &Ball,
    precision: u64,
    alternating: bool,
    run: &Run,
) -> Result<Option<(Ball, Ball)>> {
    if !x.is_exact() || precision > 96 {
        return Ok(None);
    }
    let dyadic = x.midpoint();
    let exponent = dyadic.exponent();
    if !(-24..=1).contains(&exponent) {
        return Ok(None);
    }
    let Some(mantissa) = dyadic.mantissa().to_i64() else {
        return Ok(None);
    };
    if mantissa == 0 || dyadic.abs() > verin_arithmetic::Dyadic::power_of_two(1) {
        return Ok(None);
    }
    run.check()?;
    let adjust = (-exponent - i64::from(mantissa.unsigned_abs().ilog2())).max(0) as u64;
    let scale = precision + 16 + adjust;
    if scale > 120 {
        return Ok(None);
    }
    let (factor, shift) = if exponent > 0 {
        (u128::from(mantissa.unsigned_abs()) << exponent, 0)
    } else {
        (u128::from(mantissa.unsigned_abs()), -exponent as u32)
    };
    let mut term = 1 << scale;
    let (mut even, mut odd) = (term as i128, 0i128);
    let mut n = 0;
    loop {
        n += 1;
        let Some(product) = u128::checked_mul(term, factor) else {
            return Ok(None);
        };
        term = (product >> shift) / u128::from(n);
        if term == 0 && n >= 4 {
            break;
        }
        // Sums of absolute terms are bounded by e^2 < 8; the fixed
        // point scale leaves enough space even before any cancellation.
        let signed = if alternating && n & 2 != 0 {
            -(term as i128)
        } else {
            term as i128
        };
        if n & 1 == 0 {
            even += signed;
        } else {
            odd += signed;
        }
    }
    // Flooring the exact next recurrence at each step introduces less
    // than one unit. The error in term n is at most (2/n) times the
    // previous error plus one; it stays below three units (check n=1,
    // 2, 3, then use 2/n <= 1/2). When the computed term first vanishes
    // at n >= 4, the exact omitted tail is below six units, since all
    // following ratios are at most 1/2. Bound each sum by the full error.
    let error = 3 * n + 6;
    if mantissa < 0 {
        odd = -odd;
    }
    Ok(Some((
        to_ball(Integer::from_i128(even), error, -(scale as i64))?,
        to_ball(Integer::from_i128(odd), error, -(scale as i64))?,
    )))
}
