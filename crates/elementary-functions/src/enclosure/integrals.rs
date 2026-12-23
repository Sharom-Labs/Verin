//! Ball evaluation of the exponential, logarithmic, trigonometric and Fresnel integrals.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, ErrorKind, Value};

use super::{
    balls::{exact, scale, widen, zero},
    complex::{self, Complex},
    exponential::exponential,
    gamma::upper_gamma,
    intervals::{check, is_real, is_zero, lower, magnitude, negative, positive, upper},
    logarithm::logarithm,
    oscillatory_integrals::{Primitive, real_tail},
    unary,
};

pub(crate) fn exponential_integral(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, ei)
}

pub(crate) fn logarithmic_integral(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, li)
}

pub(super) fn integer(n: i64) -> Dyadic {
    Dyadic::from_integer(&Integer::from_i64(n))
}

pub(super) fn norm(z: &Complex) -> Result<Dyadic, Error> {
    Ok(magnitude(&z.real)?.add(&magnitude(&z.imaginary)?)?)
}

pub(super) fn product(a: &Complex, b: &Complex, w: u64, run: &Run) -> Result<Complex, Error> {
    let mul = |x: &Ball, y: &Ball| x.multiply(y, w, run);
    // A provably zero imaginary component needs no cross-products or
    // rounding of a sum with zero. Keep uncertain imaginary boxes complex.
    if is_real(a) {
        let real = mul(&a.real, &b.real)?;
        return if is_real(b) {
            Ok(Complex::real(real))
        } else {
            Ok(Complex {
                real,
                imaginary: mul(&a.real, &b.imaginary)?,
            })
        };
    }
    if is_real(b) {
        return Ok(Complex {
            real: mul(&a.real, &b.real)?,
            imaginary: mul(&a.imaginary, &b.real)?,
        });
    }
    Ok(Complex {
        real: mul(&a.real, &b.real)?.subtract(&mul(&a.imaginary, &b.imaginary)?, w)?,
        imaginary: mul(&a.real, &b.imaginary)?.add(&mul(&a.imaginary, &b.real)?, w)?,
    })
}

fn divide(z: &Complex, n: i64, w: u64, run: &Run) -> Result<Complex, Error> {
    let n = exact(integer(n));
    Ok(Complex {
        real: z.real.divide(&n, w, run)?,
        imaginary: z.imaginary.divide(&n, w, run)?,
    })
}

/// Integrate the selected Taylor terms over the unit segment.
/// The stored term is z^k/k!, and the selected series may skip or negate terms.
/// Once |z|/(k+1) <= 1/2, twice the first omitted term bounds the tail.
fn integrated_series(z: &Complex, bits: u64, run: &Run, series: Series) -> Result<Complex, Error> {
    check(&z.real)?;
    check(&z.imaginary)?;
    let size = norm(z)?;
    let Some(bound) = (0..=12).find(|&e| size <= Dyadic::power_of_two(e)) else {
        return Err(ArithmeticError::NotDetermined.into());
    };
    let size_bound = 1_i64 << bound;
    // The sum of magnitudes is at most exp(size_bound) < 4^size_bound.
    let w = bits + 2 * size_bound as u64 + 32;
    let epsilon = if matches!(series, Series::FresnelSin) && !size.is_zero() && size < Dyadic::ONE {
        size.multiply_by_power_of_two(-(bits as i64))?
    } else {
        Dyadic::power_of_two(-(bits as i64))
    };
    let real = is_real(z) || (series.even() && is_zero(&z.real));
    let imaginary = series.odd() && is_zero(&z.real);
    let first = i64::from(!series.fresnel());
    let mut term = if first == 0 {
        Complex::real(super::balls::one())
    } else {
        z.clone()
    };
    let mut sum = Complex::real(zero());
    for k in first..=(4 * size_bound + 2 * bits as i64 + 32) {
        run.check()?;
        let piece = divide(&term, if series.fresnel() { 2 * k + 1 } else { k }, w, run)?;
        if size <= integer(k).multiply_by_power_of_two(-1)? {
            let tail = norm(&piece)?.multiply_by_power_of_two(1)?;
            if tail <= epsilon {
                return Ok(Complex {
                    real: if imaginary {
                        zero()
                    } else {
                        widen(sum.real, &tail)?
                    },
                    imaginary: if real {
                        zero()
                    } else {
                        widen(sum.imaginary, &tail)?
                    },
                });
            }
        }
        match series.sign(k) {
            1 => {
                sum.real = sum.real.add(&piece.real, w)?;
                sum.imaginary = sum.imaginary.add(&piece.imaginary, w)?;
            }
            -1 => {
                sum.real = sum.real.subtract(&piece.real, w)?;
                sum.imaginary = sum.imaginary.subtract(&piece.imaginary, w)?;
            }
            _ => {}
        }
        term = divide(&product(&term, z, w, run)?, k + 1, w, run)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}

pub(super) fn euler_mascheroni(bits: u64, run: &Run) -> Result<Ball, Error> {
    if bits <= 144 {
        run.check()?;
        // floor(2^160 γ). To verify the floor with rational bounds, set
        // N=64 and form H_N − 6 log(2) − 1/(2N) + Σ B_(2k)/(2k N^(2k)),
        // k=1..17. The harmonic-number Euler–Maclaurin remainder is
        // bounded by |B_36|/(36 N^36). Bound log(2) by the first 64 terms
        // of 2 atanh(1/3) and a tail of at most 9/8 of the next term.
        // Both rational endpoints have the same floor on this grid.
        let lower = Integer::from_sign_and_limbs(
            false,
            vec![0x0152_cb56_a1ce_cc3a, 0x7db0_c7a4_d1be_3f81, 0x93c4_67e3],
        );
        // Project the certified floor onto the requested working grid.
        let grid = bits + 8;
        let lower = super::fixed::shift_right(&lower, 160 - grid);
        return Ok(super::fixed::to_ball(lower, 1, -(grid as i64))?);
    }
    // For T >= 1, Ei(-T) = -∫_T^∞ exp(-t)/t dt, so
    // |γ + log(T) + series(-T)| <= exp(-T)/T < 2^-T.
    let t = exact(integer(bits as i64));
    let sum = integrated_series(&Complex::real(t.negate()), bits, run, Series::Ei)?.real;
    let log = logarithm(&t, bits, run)?;
    Ok(widen(
        (sum.add(&log, bits)?).negate(),
        &Dyadic::power_of_two(-(bits as i64)),
    )?)
}

/// Admit off-cut boxes and real principal values, never boxes containing
/// points on both the principal-value segment and a complex side.
fn pv_log(z: &Complex, w: u64, run: &Run) -> Result<Complex, Error> {
    if is_real(z) && negative(&z.real)? {
        return Ok(Complex::real(logarithm(&z.real.negate(), w, run)?));
    }
    slit_log(z, w, run)
}

pub(super) fn slit_log(z: &Complex, w: u64, run: &Run) -> Result<Complex, Error> {
    if positive(&z.real)? || positive(&z.imaginary)? || negative(&z.imaginary)? {
        return complex::log(z, w, run);
    }
    Err(ArithmeticError::NotDetermined.into())
}

pub(super) fn undefined(message: &str) -> Error {
    Error::new(ErrorKind::Undefined { condition: None }, message)
}

/// Split e⁻ˣ Ei(x) at x/2 and expand 1/(x−u) on 0≤u≤x/2.
/// After n terms the integrated geometric remainder is at most
/// 2 n!/x^(n+1). Extending each moment to infinity costs at most
/// 4 e^(−x/4)/x when n≤x/4: on the discarded interval use
/// e^(−u)≤e^(−x/4)e^(−u/2) and sum the resulting geometric majorant.
/// The part e⁻ˣ Ei(x/2) is positive and at most 2 e^(−x/2), since
/// Ei(1)<3 and its derivative above one is at most exp(x). For x≥16
/// this is at most 2 e^(−x/4)/x, using log(x)≤x/4.
fn positive_ei_tail(x: &Ball, bits: u64, run: &Run) -> Result<Option<Ball>, Error> {
    if bits > 512 || lower(x)? < integer(4 * (bits as i64 + 16)) {
        return Ok(None);
    }
    let w = bits + 24;
    let inverse = exact(Dyadic::ONE).divide(x, w, run)?;
    let floor = lower(&inverse)?;
    if floor.signum() <= 0 {
        return Ok(None);
    }
    let local = floor.multiply_by_power_of_two(-(bits as i64 + 12))?;
    let remote = magnitude(&inverse)?.multiply_by_power_of_two(-(bits as i64 + 13))?;
    let mut sum = zero();
    let mut term = inverse.clone();
    for k in 0..bits as i64 + 16 {
        run.check()?;
        let radius = magnitude(&term)?.multiply_by_power_of_two(1)?;
        if radius <= local {
            let bounded = widen(sum, &radius.add(&remote)?)?;
            return Ok(Some(bounded.multiply(&exponential(x, w, run)?, w, run)?));
        }
        sum = sum.add(&term, w)?;
        term = term
            .multiply(&inverse, w, run)?
            .multiply(&exact(integer(k + 1)), w, run)?;
    }
    Ok(None)
}

fn negative_ei_tail(x: &Ball, bits: u64, run: &Run) -> Result<Ball, Error> {
    // Ei(−x) on the real axis equals −Γ(0,x), not either lateral value.
    let value = upper_gamma(&Complex::real(x.clone()), &Complex::real(zero()), bits, run)?;
    Ok(value.real.negate())
}

fn hyperbolic_ei_tail(
    z: &Complex,
    bits: u64,
    run: &Run,
    odd: bool,
) -> Result<Option<Complex>, Error> {
    if !is_real(z) {
        return Ok(None);
    }
    let reflected = negative(&z.real)?;
    let x = if reflected {
        z.real.negate()
    } else {
        z.real.clone()
    };
    let Some(positive) = positive_ei_tail(&x, bits, run)? else {
        return Ok(None);
    };
    let negative = negative_ei_tail(&x, bits, run)?;
    let w = bits + 24;
    let value = if odd {
        positive.subtract(&negative, w)?
    } else {
        positive.add(&negative, w)?
    };
    let value = scale(&value, -1)?;
    Ok(Some(if reflected && !odd {
        Complex {
            real: value,
            imaginary: super::constants::pi_ball(w, run)?,
        }
    } else {
        Complex::real(if reflected { value.negate() } else { value })
    }))
}

pub(super) fn ei(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    check(&z.real)?;
    check(&z.imaginary)?;
    if is_real(z) && is_zero(&z.real) {
        return Err(undefined("the exponential integral is singular at zero"));
    }
    let w = bits + 24;
    if is_real(z) {
        if upper(&z.real)? <= integer(-64) {
            return Ok(Complex::real(negative_ei_tail(
                &z.real.negate(),
                bits,
                run,
            )?));
        }
        if let Some(value) = positive_ei_tail(&z.real, bits, run)? {
            return Ok(Complex::real(value));
        }
    }
    let log = pv_log(z, w, run)?;
    let sum = integrated_series(z, w, run, Series::Ei)?;
    let gamma = euler_mascheroni(w, run)?;
    Ok(Complex {
        real: log.real.add(&sum.real, w)?.add(&gamma, w)?,
        imaginary: log.imaginary.add(&sum.imaginary, w)?,
    })
}

fn li(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    check(&z.real)?;
    check(&z.imaginary)?;
    if is_real(z) && is_zero(&z.real) {
        return Ok(Complex::real(zero()));
    }
    if is_real(z) && super::intervals::is_exactly(&z.real, 1) {
        return Err(undefined("the logarithmic integral is singular at one"));
    }
    ei(&slit_log(z, bits + 24, run)?, bits, run)
}

#[derive(Clone, Copy)]
enum Series {
    Ei,
    Si,
    Ci,
    Shi,
    Chi,
    FresnelSin,
    FresnelCos,
}

impl Series {
    fn sign(self, k: i64) -> i64 {
        match (self, k % 4) {
            (Self::Ei, _)
            | (Self::Si | Self::FresnelSin, 1)
            | (Self::Ci | Self::FresnelCos, 0)
            | (Self::Shi, 1 | 3)
            | (Self::Chi, 0 | 2) => 1,
            (Self::Si | Self::FresnelSin, 3) | (Self::Ci | Self::FresnelCos, 2) => -1,
            _ => 0,
        }
    }

    fn fresnel(self) -> bool {
        matches!(self, Self::FresnelCos | Self::FresnelSin)
    }

    fn even(self) -> bool {
        matches!(self, Self::Ci | Self::Chi | Self::FresnelCos)
    }

    fn odd(self) -> bool {
        matches!(self, Self::Si | Self::Shi | Self::FresnelSin)
    }
}

pub(crate) fn sine_integral(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| {
        if is_real(z)
            && let Some(value) = real_tail(&z.real, bits, run, Primitive::Sine)?
        {
            return Ok(value);
        }
        integrated_series(z, bits, run, Series::Si)
    })
}

pub(crate) fn hyperbolic_sine_integral(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| {
        if let Some(value) = hyperbolic_ei_tail(z, bits, run, true)? {
            return Ok(value);
        }
        integrated_series(z, bits, run, Series::Shi)
    })
}

fn cosine_family(z: &Complex, bits: u64, run: &Run, series: Series) -> Result<Complex, Error> {
    check(&z.real)?;
    check(&z.imaginary)?;
    if is_real(z) && is_zero(&z.real) {
        return Err(undefined("the cosine integrals are singular at zero"));
    }
    let w = bits + 24;
    if matches!(series, Series::Ci)
        && is_real(z)
        && let Some(value) = real_tail(&z.real, bits, run, Primitive::Cosine)?
    {
        return Ok(value);
    }
    if matches!(series, Series::Chi)
        && let Some(value) = hyperbolic_ei_tail(z, bits, run, false)?
    {
        return Ok(value);
    }
    // The negative axis takes the principal logarithm (+iπ), not the real
    // principal value of the exponential integral.
    let log = if is_real(z) && negative(&z.real)? {
        complex::log(z, w, run)?
    } else {
        slit_log(z, w, run)?
    };
    let sum = integrated_series(z, w, run, series)?;
    let gamma = euler_mascheroni(w, run)?;
    Ok(Complex {
        real: log.real.add(&sum.real, w)?.add(&gamma, w)?,
        imaginary: log.imaginary.add(&sum.imaginary, w)?,
    })
}

pub(crate) fn cosine_integral(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| {
        cosine_family(z, bits, run, Series::Ci)
    })
}

pub(crate) fn hyperbolic_cosine_integral(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| {
        cosine_family(z, bits, run, Series::Chi)
    })
}

fn fresnel(z: &Complex, bits: u64, run: &Run, series: Series) -> Result<Complex, Error> {
    check(&z.real)?;
    check(&z.imaginary)?;
    let w = bits + 24;
    let primitive = if matches!(series, Series::FresnelSin) {
        Primitive::FresnelSine
    } else {
        Primitive::FresnelCosine
    };
    if is_real(z)
        && let Some(value) = real_tail(&z.real, bits, run, primitive)?
    {
        return Ok(value);
    }
    // On t=u*z, sin/cos(πt²/2) is sin/cos(v*u²), v=πz²/2.
    // Integrating (v*u²)^k/k! over 0<=u<=1 divides the term by 2k+1.
    let half_pi = super::balls::scale(&super::constants::pi_ball(w, run)?, -1)?;
    let phase = product(&product(z, z, w, run)?, &Complex::real(half_pi), w, run)?;
    product(z, &integrated_series(&phase, w, run, series)?, w, run)
}

pub(crate) fn fresnel_sine(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| {
        fresnel(z, bits, run, Series::FresnelSin)
    })
}

pub(crate) fn fresnel_cosine(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| {
        fresnel(z, bits, run, Series::FresnelCos)
    })
}
