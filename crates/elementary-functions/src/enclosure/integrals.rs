//! Ball evaluation of the exponential, logarithmic, trigonometric and Fresnel integrals.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, ErrorKind, Value};

use super::{
    balls::{exact, widen, zero},
    complex::{self, Complex},
    intervals::{check, is_real, is_zero, magnitude, negative, positive},
    logarithm::logarithm,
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

/// For T > 0, Ei(-T) = -∫_T^∞ exp(-t)/t dt, so
/// |gamma + log(T) + series(-T)| <= exp(-T)/T < 2^-T for T >= 1.
pub(super) fn euler_mascheroni(bits: u64, run: &Run) -> Result<Ball, Error> {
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

fn ei(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    check(&z.real)?;
    check(&z.imaginary)?;
    if is_real(z) && is_zero(&z.real) {
        return Err(undefined("the exponential integral is singular at zero"));
    }
    let w = bits + 24;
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
        integrated_series(z, bits, run, Series::Si)
    })
}

pub(crate) fn hyperbolic_sine_integral(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| {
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
