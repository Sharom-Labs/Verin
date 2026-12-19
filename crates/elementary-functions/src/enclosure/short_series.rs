//! Stack-only Taylor sums for short dyadic points with |x| <= 2.
//! Other inputs keep the ordinary ball kernels, including their range
//! reduction, branch handling and treatment of nonzero input radii.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use verin_execution::Run;

use super::complex::Complex;
use super::fixed::Result;

/// Convert a stack fixed-point value without allocating to shift its low
/// zeros out (or first boxing a wide, unnormalized mantissa).
pub(super) fn dyadic_from_stack(word: i128, exponent: i64) -> Result<Dyadic> {
    if word == 0 {
        return Ok(Dyadic::ZERO);
    }
    let zeros = word.trailing_zeros();
    let exponent = exponent
        .checked_add(i64::from(zeros))
        .ok_or(ArithmeticError::ExponentOutOfRange)?;
    Dyadic::from_parts(Integer::from_i128(word >> zeros), exponent)
}

struct Sum {
    even: i128,
    odd: i128,
    error: u64,
    exponent: i64,
}

/// A fixed-point ball kept on the stack for short products. Both the
/// midpoint and error are magnitudes in units of 2^exponent, except that
/// the midpoint carries a sign.
#[derive(Clone, Copy)]
struct Fixed {
    midpoint: i128,
    error: u128,
    exponent: i64,
}

impl Fixed {
    fn narrow(self) -> Self {
        // Bound the product of two midpoint mantissas by 2^124. Keep
        // discarded midpoint bits in the outward-rounded error.
        self.round_outward(62)
    }

    fn round_outward(self, width: u32) -> Self {
        let magnitude = self.midpoint.unsigned_abs();
        let shift = 128u32.saturating_sub(magnitude.leading_zeros() + width);
        let top = magnitude >> shift;
        let discarded = magnitude - (top << shift);
        let unit = 1u128 << shift;
        let error = (discarded + self.error).div_ceil(unit);
        Self {
            midpoint: if self.midpoint < 0 {
                -(top as i128)
            } else {
                top as i128
            },
            error,
            exponent: self.exponent + i64::from(shift),
        }
    }

    /// Align a narrowed box to a coarser grid. Drop centre bits toward
    /// zero and include them when rounding the new radius up.
    fn coarsen(self, exponent: i64) -> Option<Self> {
        let shift = u32::try_from(exponent - self.exponent).ok()?;
        let unit = 1u128.checked_shl(shift)?;
        let magnitude = self.midpoint.unsigned_abs();
        let rounded = magnitude >> shift;
        let error = (magnitude % unit + self.error).div_ceil(unit);
        Some(Self {
            midpoint: if self.midpoint < 0 {
                -(rounded as i128)
            } else {
                rounded as i128
            },
            error,
            exponent,
        })
    }

    fn plus(self, other: Self) -> Option<Self> {
        let exponent = self.exponent.max(other.exponent);
        let a = self.coarsen(exponent)?;
        let b = other.coarsen(exponent)?;
        Some(
            Self {
                midpoint: a.midpoint + b.midpoint,
                error: a.error + b.error,
                exponent,
            }
            .narrow(),
        )
    }

    /// Directed bounds for a sign-separated quotient on the stack.
    /// Both inputs are narrowed; up to 64 extra numerator bits fit.
    fn over(self, other: Self) -> Option<Self> {
        let n = self.midpoint.unsigned_abs();
        let d = other.midpoint.unsigned_abs();
        if d <= other.error || n < self.error {
            return None;
        }
        let unit = 1u128 << 64;
        let lo = (n - self.error).checked_mul(unit)? / (d + other.error);
        let hi = (n + self.error)
            .checked_mul(unit)?
            .div_ceil(d - other.error);
        // Average without summing two potentially large endpoints.
        let error = (hi - lo).div_ceil(2);
        if error > i128::MAX as u128 {
            return None;
        }
        let centre = i128::try_from(hi - error).ok()?;
        Some(Self {
            midpoint: if (self.midpoint < 0) != (other.midpoint < 0) {
                -centre
            } else {
                centre
            },
            error,
            exponent: self.exponent - other.exponent - 64,
        })
    }

    /// A single cell on the 2^-60 grid, represented by its odd midpoint
    /// on the half-step grid. Both ends of the fixed-point box must lie
    /// in the same cell. If not, retain the original enclosure.
    fn cell(self, bits: u64) -> Option<i64> {
        let shift = u32::try_from((-60i64).checked_sub(self.exponent)?).ok()?;
        let error = i128::try_from(self.error).ok()?;
        let lo = self.midpoint.checked_sub(error)?.checked_shr(shift)?;
        let hi = self.midpoint.checked_add(error)?.checked_shr(shift)?;
        if lo != hi {
            return None;
        }
        let m = i64::try_from(lo.checked_mul(2)?.checked_add(1)?).ok()?;
        // Do not trade away relative accuracy near zero for a shorter
        // return value. The midpoint needs at least `bits` binary digits.
        (m.unsigned_abs() >= 1 << (bits - 1)).then_some(m)
    }

    fn output(self, bits: u64) -> Result<Ball> {
        // At ordinary working precision keep the signed mantissa inline.
        // The radius includes all discarded bits before it is rounded up.
        if bits <= 61 {
            self.round_outward(63).ball()
        } else {
            self.ball()
        }
    }

    fn ball(self) -> Result<Ball> {
        let error = i128::try_from(self.error).map_err(|_| ArithmeticError::NotDetermined)?;
        Ball::new(
            dyadic_from_stack(self.midpoint, self.exponent)?,
            &dyadic_from_stack(error, self.exponent)?,
        )
    }

    fn times(self, other: Self) -> Self {
        // Two narrowed midpoints are less than 2^62 each. The errors
        // after narrowing are no larger than the (small) series errors
        // plus one. The product and its bound both fit in i128.
        debug_assert!(self.midpoint.unsigned_abs() < 1 << 62);
        debug_assert!(other.midpoint.unsigned_abs() < 1 << 62);
        let error = self.error * other.midpoint.unsigned_abs()
            + other.error * self.midpoint.unsigned_abs()
            + self.error * other.error;
        Self {
            midpoint: self.midpoint * other.midpoint,
            error,
            exponent: self.exponent + other.exponent,
        }
        .narrow()
    }
}

impl Sum {
    fn on_grid(&self, midpoint: i128) -> Fixed {
        Fixed {
            midpoint,
            error: u128::from(self.error),
            exponent: self.exponent,
        }
    }
}

/// `exp` is the sum of the even and odd series. Combine on their shared
/// grid, then apply the circular factors directly when they are short.
pub(super) fn exp(z: &Complex, bits: u64, run: &Run) -> Result<Option<Complex>> {
    let Some(real) = sum(&z.real, bits, false, run)? else {
        return Ok(None);
    };
    let magnitude = real.on_grid(real.even + real.odd);
    if super::intervals::is_real(z) {
        return Ok(Some(Complex::real(magnitude.output(bits)?)));
    }
    let (sine, cosine) = match sum(&z.imaginary, bits, true, run)? {
        Some(imaginary) if bits <= 61 => {
            let magnitude = magnitude.narrow();
            return Ok(Some(Complex {
                real: magnitude
                    .times(imaginary.on_grid(imaginary.even).narrow())
                    .ball()?,
                imaginary: magnitude
                    .times(imaginary.on_grid(imaginary.odd).narrow())
                    .ball()?,
            }));
        }
        Some(s) => (s.on_grid(s.odd).ball()?, s.on_grid(s.even).ball()?),
        None => super::trigonometric::sine_cosine(&z.imaginary, bits, run)?,
    };
    let magnitude = magnitude.ball()?;
    Ok(Some(Complex {
        real: magnitude.multiply(&cosine, bits, run)?,
        imaginary: magnitude.multiply(&sine, bits, run)?,
    }))
}

/// Real-point shortcuts outside the enclosure kernels. A compact result
/// carries one already-proved cell; other successful short sums keep
/// their ordinary ball without repeating any series work.
#[derive(Clone, Copy)]
pub(super) enum RealSeries {
    Exp,
    Sinh,
    Cosh,
    Tanh,
}

pub(super) fn real_point(
    word: i64,
    exponent: i64,
    bits: u64,
    mode: RealSeries,
    run: &Run,
) -> Result<Option<verin_kernel::Value>> {
    use verin_kernel::Value;
    let value = if let Some(value) = horner_point(word, exponent, mode, run)? {
        value
    } else {
        let Some(sum) = sum_word(word, exponent, bits, false, run)? else {
            return Ok(None);
        };
        match mode {
            RealSeries::Exp => sum.on_grid(sum.even + sum.odd),
            RealSeries::Sinh => sum.on_grid(sum.odd),
            RealSeries::Cosh => sum.on_grid(sum.even),
            RealSeries::Tanh => {
                let Some(quotient) = sum
                    .on_grid(sum.odd)
                    .narrow()
                    .over(sum.on_grid(sum.even).narrow())
                else {
                    return Ok(None);
                };
                quotient
            }
        }
    };
    if let Some(m) = value.cell(bits) {
        return Ok(Some(Value::Integer(Integer::from_i64(m))));
    }
    let ball = if matches!(mode, RealSeries::Tanh) {
        value.ball()?
    } else {
        value.output(bits)?
    };
    Ok(Some(super::encode(&Complex::real(ball))))
}

const HORNER_BITS: i64 = 110;
const HORNER_COEFFICIENTS: [i128; 33] = {
    let mut coefficients = [0; 33];
    coefficients[0] = 1 << HORNER_BITS;
    let mut n = 1;
    while n < coefficients.len() {
        // floor(floor(Q / (n - 1)!) / n) = floor(Q / n!).
        coefficients[n] = coefficients[n - 1] / n as i128;
        n += 1;
    }
    coefficients
};

/// Taylor evaluation with no divisions at runtime. Floor each coefficient
/// and each multiply on a common grid. With |x| <= 2, each of these errors
/// is amplified by at most 2^n at degree n (or 4^n in the squared
/// argument). Their total is below 2 * sum(2^n, n=0..32) grid units.
/// The exact omitted Taylor tail is below 2^-88: 33! > 2^122 and the
/// ratios after term 33 are below 1/2. A 2^-75 radius covers both losses.
fn horner_point(word: i64, exponent: i64, mode: RealSeries, run: &Run) -> Result<Option<Fixed>> {
    let (word, shift) = if exponent > 0 {
        (i128::from(word) << 1, 0)
    } else {
        (i128::from(word), -exponent as u32)
    };
    // Do not use an absolute grid for tiny odd results. The normalized
    // numerator limit also bounds all intermediate products: the Horner
    // accumulators have magnitude < 8 * 2^110, and multipliers < 2^14.
    if word.abs() >= 128 || word.abs() > 2i128 << shift || word.abs() * 4 < 1i128 << shift {
        return Ok(None);
    }
    run.check()?;
    let fixed = |midpoint| Fixed {
        midpoint,
        exponent: -HORNER_BITS,
        error: 1 << 35,
    };
    let parity = |offset: usize| {
        let squared = word * word;
        let mut total = 0;
        for coefficient in HORNER_COEFFICIENTS[offset..].iter().step_by(2).rev() {
            total = ((total * squared) >> (2 * shift)) + coefficient;
        }
        fixed(if offset == 1 {
            (total * word) >> shift
        } else {
            total
        })
    };
    Ok(match mode {
        RealSeries::Exp => {
            let mut total = 0;
            for coefficient in HORNER_COEFFICIENTS.iter().rev() {
                total = ((total * word) >> shift) + coefficient;
            }
            Some(fixed(total))
        }
        RealSeries::Sinh => Some(parity(1)),
        RealSeries::Cosh => Some(parity(0)),
        RealSeries::Tanh => parity(1).narrow().over(parity(0).narrow()),
    })
}

/// Exact division by a small series index using native word division.
/// Split off 56 low bits: the remainder of the first division then fits
/// beside them in another word. The series kernel bounds `index` below 128.
#[inline]
fn divide_term(value: u128, index: u64) -> u128 {
    if value <= u128::from(u64::MAX) {
        return u128::from(value as u64 / index);
    }
    const SHIFT: u32 = 56;
    let upper = (value >> SHIFT) as u64;
    let quotient = upper / index;
    let remainder = upper - quotient * index;
    let low = (remainder << SHIFT) | (value as u64 & ((1 << SHIFT) - 1));
    (u128::from(quotient) << SHIFT) | u128::from(low / index)
}

fn sum(x: &Ball, precision: u64, alternating: bool, run: &Run) -> Result<Option<Sum>> {
    if !x.is_exact() {
        return Ok(None);
    }
    sum_point(x.midpoint(), precision, alternating, run)
}

fn sum_point(dyadic: &Dyadic, precision: u64, alternating: bool, run: &Run) -> Result<Option<Sum>> {
    if precision > 96 {
        return Ok(None);
    }
    let Some(word) = dyadic.mantissa().to_i64() else {
        return Ok(None);
    };
    let exponent = dyadic.exponent();
    if !(-24..=1).contains(&exponent) {
        return Ok(None);
    }
    sum_word(word, exponent, precision, alternating, run)
}

/// Evaluate a short word with exponent in -24..=1.
fn sum_word(
    mantissa: i64,
    exponent: i64,
    precision: u64,
    alternating: bool,
    run: &Run,
) -> Result<Option<Sum>> {
    if mantissa == 0 {
        return Ok(Some(Sum {
            even: 1,
            odd: 0,
            error: 0,
            exponent: 0,
        }));
    }
    if mantissa.unsigned_abs() > 1 << (1 - exponent) {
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
    let mut n = 0u64;
    loop {
        n += 1;
        let Some(product) = u128::checked_mul(term, factor) else {
            return Ok(None);
        };
        let scaled = product >> shift;
        // The running term stays <= 2 * 2^scale, and |x| <= 2.
        // Use the full-width fallback if the 56-bit split leaves >64 bits
        // on top. This cannot happen for ordinary working precision.
        term = if n < 128 && scaled >> 120 == 0 {
            divide_term(scaled, n)
        } else {
            scaled / u128::from(n)
        };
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
pub(super) fn circular_pair(
    z: &Complex,
    bits: u64,
    run: &Run,
) -> Result<Option<(Complex, Complex)>> {
    let Some(a) = sum(&z.real, bits, true, run)? else {
        return Ok(None);
    };
    let (a_even, a_odd) = (a.on_grid(a.even), a.on_grid(a.odd));
    if super::intervals::is_real(z) {
        return Ok(Some((
            Complex::real(a_odd.output(bits)?),
            Complex::real(a_even.output(bits)?),
        )));
    }
    let Some(b) = sum(&z.imaginary, bits, false, run)? else {
        return Ok(None);
    };
    let (b_even, b_odd) = (b.on_grid(b.even), b.on_grid(b.odd));
    if bits <= 61 {
        let (a_even, a_odd, b_even, b_odd) = (
            a_even.narrow(),
            a_odd.narrow(),
            b_even.narrow(),
            b_odd.narrow(),
        );
        let even_imaginary = a_odd.times(b_odd).ball()?;
        return Ok(Some((
            Complex {
                real: a_odd.times(b_even).ball()?,
                imaginary: a_even.times(b_odd).ball()?,
            },
            Complex {
                real: a_even.times(b_even).ball()?,
                imaginary: even_imaginary.negate(),
            },
        )));
    }
    let (a_even, a_odd, b_even, b_odd) =
        (a_even.ball()?, a_odd.ball()?, b_even.ball()?, b_odd.ball()?);
    let work = bits + 8;
    let even_imaginary = a_odd.multiply(&b_odd, work, run)?;
    Ok(Some((
        Complex {
            real: a_odd.multiply(&b_even, work, run)?,
            imaginary: a_even.multiply(&b_odd, work, run)?,
        },
        Complex {
            real: a_even.multiply(&b_even, work, run)?,
            imaginary: even_imaginary.negate(),
        },
    )))
}

/// Select one hyperbolic function after summing the short series. Only
/// materialize the requested products and output box.
pub(super) fn hyperbolic(
    z: &Complex,
    bits: u64,
    cosine: bool,
    run: &Run,
) -> Result<Option<Complex>> {
    let Some(a) = sum(&z.real, bits, false, run)? else {
        return Ok(None);
    };
    let (real, imaginary) = if cosine {
        (a.even, a.odd)
    } else {
        (a.odd, a.even)
    };
    if super::intervals::is_real(z) {
        return Ok(Some(Complex::real(a.on_grid(real).output(bits)?)));
    }
    let Some(b) = sum(&z.imaginary, bits, true, run)? else {
        return Ok(None);
    };
    let product = |a: Fixed, b: Fixed| {
        if bits <= 61 {
            a.narrow().times(b.narrow()).ball()
        } else {
            a.ball()?.multiply(&b.ball()?, bits + 8, run)
        }
    };
    Ok(Some(Complex {
        real: product(a.on_grid(real), b.on_grid(b.even))?,
        imaginary: product(a.on_grid(imaginary), b.on_grid(b.odd))?,
    }))
}

/// The real and imaginary parts share a positive sum-of-squares
/// denominator: cos²(a) + sinh²(b) for tan, sinh²(a) + cos²(b) for tanh. If the denominator box cannot
/// exclude zero, defer to the usual pole and branch handling.
pub(super) fn quotient(
    z: &Complex,
    bits: u64,
    circular: bool,
    run: &Run,
) -> Result<Option<Complex>> {
    let Some(a) = sum(&z.real, bits, circular, run)? else {
        return Ok(None);
    };
    let (a_even, a_odd) = (a.on_grid(a.even), a.on_grid(a.odd));
    let work = bits + 8;
    if super::intervals::is_real(z) {
        if bits <= 61
            && let Some(value) = a_odd.narrow().over(a_even.narrow())
        {
            return Ok(Some(Complex::real(value.ball()?)));
        }
        let denominator = a_even.ball()?;
        if denominator.contains_zero() {
            return Ok(None);
        }
        return Ok(Some(Complex::real(a_odd.ball()?.divide(
            &denominator,
            work,
            run,
        )?)));
    }
    let Some(b) = sum(&z.imaginary, bits, !circular, run)? else {
        return Ok(None);
    };
    let (b_even, b_odd) = (b.on_grid(b.even), b.on_grid(b.odd));
    let (x, y) = if circular {
        (a_even, b_odd)
    } else {
        (a_odd, b_even)
    };
    if bits <= 61 {
        let (a_odd, a_even, b_odd, b_even, x, y) = (
            a_odd.narrow(),
            a_even.narrow(),
            b_odd.narrow(),
            b_even.narrow(),
            x.narrow(),
            y.narrow(),
        );
        if let Some(denominator) = x.times(x).plus(y.times(y))
            && let Some(real) = a_odd.times(a_even).over(denominator)
            && let Some(imaginary) = b_odd.times(b_even).over(denominator)
        {
            return Ok(Some(Complex {
                real: real.ball()?,
                imaginary: imaginary.ball()?,
            }));
        }
    }
    let product = |u: Fixed, v: Fixed| {
        if bits <= 61 {
            u.narrow().times(v.narrow()).ball()
        } else {
            u.ball()?.multiply(&v.ball()?, work, run)
        }
    };
    let denominator = product(x, x)?.add(&product(y, y)?, work)?;
    if denominator.contains_zero() {
        return Ok(None);
    }
    Ok(Some(Complex {
        real: product(a_odd, a_even)?.divide(&denominator, work, run)?,
        imaginary: product(b_odd, b_even)?.divide(&denominator, work, run)?,
    }))
}
