//! Stack-only Taylor sums for short dyadic points with |x| <= 2.
//! Other inputs keep the ordinary ball kernels, including their range
//! reduction, branch handling and treatment of nonzero input radii.

use verin_arithmetic::{Ball, Integer};
use verin_execution::Run;

use super::complex::Complex;
use super::fixed::{Result, to_ball};

struct Sum {
    even: i128,
    odd: i128,
    error: u64,
    exponent: i64,
}

/// `exp` is the sum of the even and odd series. Combine on their shared
/// grid, where there is no rounding cost or extra enclosure to construct.
pub(super) fn exp(x: &Ball, bits: u64, run: &Run) -> Result<Option<Ball>> {
    sum(x, bits, false, run)?
        .map(|s| to_ball(Integer::from_i128(s.even + s.odd), s.error, s.exponent))
        .transpose()
}

/// Even and odd Taylor sums, optionally with alternating signs within each.
/// This is (cosh, sinh) when positive, and (cos, sin) when alternating.
pub(super) fn pair(
    x: &Ball,
    precision: u64,
    alternating: bool,
    run: &Run,
) -> Result<Option<(Ball, Ball)>> {
    sum(x, precision, alternating, run)?
        .map(|s| {
            Ok((
                to_ball(Integer::from_i128(s.even), s.error, s.exponent)?,
                to_ball(Integer::from_i128(s.odd), s.error, s.exponent)?,
            ))
        })
        .transpose()
}

fn sum(x: &Ball, precision: u64, alternating: bool, run: &Run) -> Result<Option<Sum>> {
    if !x.is_exact() || precision > 96 {
        return Ok(None);
    }
    let dyadic = x.midpoint();
    if dyadic.is_zero() {
        return Ok(Some(Sum {
            even: 1,
            odd: 0,
            error: 0,
            exponent: 0,
        }));
    }
    let exponent = dyadic.exponent();
    if !(-24..=1).contains(&exponent) {
        return Ok(None);
    }
    let Some(mantissa) = dyadic.mantissa().to_i64() else {
        return Ok(None);
    };
    if dyadic.abs() > verin_arithmetic::Dyadic::power_of_two(1) {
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
    // following ratios are at most 1/2. The full error bounds both the
    // combined sum and each part separately.
    let error = 3 * n + 6;
    if mantissa < 0 {
        odd = -odd;
    }
    Ok(Some(Sum {
        even,
        odd,
        error,
        exponent: -(scale as i64),
    }))
}

/// Compose the even/odd real sums directly on short complex points. `None`
/// leaves the argument reduction, pole checks and interval handling to the
/// ordinary kernels.
pub(super) fn complex_pair(
    z: &Complex,
    bits: u64,
    circular: bool,
    run: &Run,
) -> Result<Option<(Complex, Complex)>> {
    let Some((a_even, a_odd)) = pair(&z.real, bits, circular, run)? else {
        return Ok(None);
    };
    if super::intervals::is_real(z) {
        return Ok(Some((Complex::real(a_odd), Complex::real(a_even))));
    }
    let Some((b_even, b_odd)) = pair(&z.imaginary, bits, !circular, run)? else {
        return Ok(None);
    };
    let work = bits + 8;
    let even_imaginary = a_odd.multiply(&b_odd, work, run)?;
    Ok(Some((
        Complex {
            real: a_odd.multiply(&b_even, work, run)?,
            imaginary: a_even.multiply(&b_odd, work, run)?,
        },
        Complex {
            real: a_even.multiply(&b_even, work, run)?,
            imaginary: if circular {
                even_imaginary.negate()
            } else {
                even_imaginary
            },
        },
    )))
}

/// tanh(a + bi) = (sinh(a)cosh(a) + i sin(b)cos(b)) / (sinh²(a) + cos²(b)).
pub(super) fn tanh(z: &Complex, bits: u64, run: &Run) -> Result<Option<Complex>> {
    let Some((ch, sh)) = pair(&z.real, bits, false, run)? else {
        return Ok(None);
    };
    let work = bits + 8;
    if super::intervals::is_real(z) {
        return Ok(Some(Complex::real(sh.divide(&ch, work, run)?)));
    }
    let Some((cos, sin)) = pair(&z.imaginary, bits, true, run)? else {
        return Ok(None);
    };
    let denominator = sh
        .multiply(&sh, work, run)?
        .add(&cos.multiply(&cos, work, run)?, work)?;
    if denominator.contains_zero() {
        return Ok(None);
    }
    Ok(Some(Complex {
        real: sh
            .multiply(&ch, work, run)?
            .divide(&denominator, work, run)?,
        imaginary: sin
            .multiply(&cos, work, run)?
            .divide(&denominator, work, run)?,
    }))
}
