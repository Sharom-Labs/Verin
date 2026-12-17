//! `sinh`, `cosh`, `tanh`.
//!
//! Real: from `e^x` and `e^-x = 1/e^x` in ball arithmetic, with extra
//! working bits near zero where `e^x - e^-x` cancels (so `sinh` and `tanh`
//! stay relatively accurate), and the odd near-zero bound for tiny
//! arguments. The argument's radius enters through `exp` (for `sinh` that
//! gives the width `r cosh m`, for `cosh` at most `r cosh m`), or for
//! `tanh` through `tanh' = sech² <= min(1, 4 e^(2r) e^(-2|m|))`.
//!
//! Complex: `sinh(x + iy) = sinh x cos y + i cosh x sin y`, `cosh(x + iy) =
//! cosh x cos y + i sinh x sin y`, and `tanh(x + iy) = (sinh 2x + i sin 2y)
//! / (cosh 2x + cos 2y)` (a real denominator, zero exactly at the poles
//! `iπ/2 + kπi`).

use cedar_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use cedar_execution::Run;
use cedar_kernel::Error;

use super::balls::{GUARD, one, relative_bits, scale};
use super::complex::{Complex, sine_and_cosine};
use super::exponential::exponential;
use super::intervals::{Result, is_real, is_zero, lower, quotient_up, settle, spread};
use super::near_zero::odd_near_zero;

/// `(sinh x, cosh x)` over a real ball, `sinh` relatively accurate.
pub(crate) fn sinh_cosh(x: &Ball, precision: u64, run: &Run) -> Result<(Ball, Ball)> {
    let working = precision + GUARD + relative_bits(x.midpoint(), precision);
    let up = exponential(x, working, run)?;
    let down = one().divide(&up, working, run)?;
    Ok((
        scale(&up.subtract(&down, working)?, -1)?,
        scale(&up.add(&down, working)?, -1)?,
    ))
}

pub(crate) fn sinh_real(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if let Some(value) = odd_near_zero(x, precision, run)? {
        return Ok(value);
    }
    Ok(sinh_cosh(x, precision, run)?.0)
}

pub(crate) fn cosh_real(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if is_zero(x) {
        return Ok(one());
    }
    let working = precision + GUARD;
    let up = exponential(x, working, run)?;
    let down = one().divide(&up, working, run)?;
    scale(&up.add(&down, working)?, -1)
}

/// The size from which `tanh` is `±1` within `2^-(precision + GUARD)`:
/// `1 - tanh a = 2 / (e^(2a) + 1) < 2 e^(-2a)`, far below that for `a >=
/// precision + GUARD`.
fn saturation(precision: u64) -> Dyadic {
    Dyadic::from_integer(&Integer::from_u64(precision + GUARD))
}

/// `±1` with the saturation error, on the side of `sign`.
fn saturated(negative: bool, precision: u64) -> Result<Ball> {
    let error = Dyadic::power_of_two(-((precision + GUARD) as i64) - 1);
    let middle = Dyadic::ONE.subtract(&error)?;
    let middle = if negative { middle.negate() } else { middle };
    Ball::new(middle, &error)
}

pub(crate) fn tanh_real(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if let Some(value) = odd_near_zero(x, precision, run)? {
        return Ok(value);
    }
    let m = x.midpoint();
    let r = x.radius();
    let limit = saturation(precision);
    if m.abs().subtract(r)? >= limit {
        return saturated(m.is_negative(), precision);
    }
    if m.abs() >= limit {
        // tanh' <= 1.
        return spread(saturated(m.is_negative(), precision)?, r, &Dyadic::ONE, run);
    }
    let working = precision + GUARD + relative_bits(m, precision);
    let twice = Ball::from_dyadic(m.abs().multiply_by_power_of_two(1)?);
    let growth = exponential(&twice, working, run)?;
    let value =
        growth
            .subtract(&one(), working)?
            .divide(&growth.add(&one(), working)?, working, run)?;
    let value = if m.is_negative() {
        value.negate()
    } else {
        value
    };
    // sech²(ξ) <= 4 e^(-2|ξ|) <= 4 e^(2r) / e^(2|m|) <= 12 / e^(2|m|) for r <= 1/2.
    let slope = if *r > Dyadic::power_of_two(-1) {
        Dyadic::ONE
    } else {
        let bound = quotient_up(
            &Dyadic::from_integer(&Integer::from_i64(12)),
            &lower(&growth)?,
            run,
        )?;
        if bound < Dyadic::ONE {
            bound
        } else {
            Dyadic::ONE
        }
    };
    spread(value, r, &slope, run)
}

/// `(sin y, cos y)` of a real ball.
fn sine_cosine(y: &Ball, precision: u64, run: &Run) -> std::result::Result<(Ball, Ball), Error> {
    let (sine, cosine) = sine_and_cosine(&Complex::real(y.clone()), precision, run)?;
    Ok((sine.real, cosine.real))
}

pub(crate) fn sinh(z: &Complex, precision: u64, run: &Run) -> std::result::Result<Complex, Error> {
    if is_real(z) {
        return Ok(Complex::real(sinh_real(&z.real, precision, run)?));
    }
    settle(complex_sinh_cosh(z, precision, run).map(|(sinh, _)| sinh))
}

pub(crate) fn cosh(z: &Complex, precision: u64, run: &Run) -> std::result::Result<Complex, Error> {
    if is_real(z) {
        return Ok(Complex::real(cosh_real(&z.real, precision, run)?));
    }
    settle(complex_sinh_cosh(z, precision, run).map(|(_, cosh)| cosh))
}

fn complex_sinh_cosh(
    z: &Complex,
    precision: u64,
    run: &Run,
) -> std::result::Result<(Complex, Complex), Error> {
    let working = precision + GUARD;
    let (sh, ch) = sinh_cosh(&z.real, working, run)?;
    let (sine, cosine) = sine_cosine(&z.imaginary, working, run)?;
    let sinh = Complex {
        real: sh.multiply(&cosine, working, run)?,
        imaginary: ch.multiply(&sine, working, run)?,
    };
    let cosh = Complex {
        real: ch.multiply(&cosine, working, run)?,
        imaginary: sh.multiply(&sine, working, run)?,
    };
    Ok((sinh, cosh))
}

pub(crate) fn tanh(z: &Complex, precision: u64, run: &Run) -> std::result::Result<Complex, Error> {
    if is_real(z) {
        return Ok(Complex::real(tanh_real(&z.real, precision, run)?));
    }
    settle(complex_tanh(z, precision, run))
}

fn complex_tanh(z: &Complex, precision: u64, run: &Run) -> std::result::Result<Complex, Error> {
    let x = &z.real;
    let low = x.midpoint().abs().subtract(x.radius())?;
    if low >= saturation(precision) {
        // |tanh z ∓ 1| = 2 / |e^(±2z) + 1| <= 2 / (e^(2|x|) - 1), far below
        // the error of `saturated`.
        let error = Dyadic::power_of_two(-((precision + GUARD) as i64));
        let one = if x.midpoint().is_negative() {
            Dyadic::ONE.negate()
        } else {
            Dyadic::ONE
        };
        return Ok(Complex {
            real: Ball::new(one, &error)?,
            imaginary: Ball::new(Dyadic::ZERO, &error)?,
        });
    }
    let working = precision + GUARD;
    let (sh, ch) = sinh_cosh(&scale(x, 1)?, working, run)?;
    let (sine, cosine) = sine_cosine(&scale(&z.imaginary, 1)?, working, run)?;
    let denominator = ch.add(&cosine, working)?;
    if denominator.contains_zero() {
        return Err(Error::from(ArithmeticError::NotDetermined));
    }
    Ok(Complex {
        real: sh.divide(&denominator, working, run)?,
        imaginary: sine.divide(&denominator, working, run)?,
    })
}
