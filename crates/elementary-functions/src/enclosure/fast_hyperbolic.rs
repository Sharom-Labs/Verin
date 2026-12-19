//! Shared high-precision real hyperbolic pair used in complex circular
//! and hyperbolic functions.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use verin_execution::Run;
use verin_kernel::Error;

use super::balls::{GUARD, one, relative_bits, scale, zero};
use super::complex::Complex;
use super::fast_exponential;
use super::fixed::Result;
use super::intervals::{is_real, lower, quotient_up, settle, spread};
use super::near_zero::odd_near_zero;

pub(super) fn real_pair(x: &Ball, precision: u64, run: &Run) -> Result<(Ball, Ball)> {
    if super::intervals::is_zero(x) {
        return Ok((zero(), one()));
    }
    let working = precision + GUARD + relative_bits(x.midpoint(), precision);
    // Evaluate at the side with nonnegative midpoint, so the reciprocal
    // can produce the negative exponential without extra range reduction.
    let negative = x.midpoint().is_negative();
    let arg = if negative { x.negate() } else { x.clone() };
    let up = fast_exponential::evaluate(&arg, working, run)?;
    let down = one().divide(&up, working, run)?;
    let sinh = scale(&up.subtract(&down, working)?, -1)?;
    let cosh = scale(&up.add(&down, working)?, -1)?;
    Ok((if negative { sinh.negate() } else { sinh }, cosh))
}

pub(super) fn sinh(z: &Complex, precision: u64, run: &Run) -> std::result::Result<Complex, Error> {
    if is_real(z) {
        if let Some(value) = odd_near_zero(&z.real, precision, run)? {
            return Ok(Complex::real(value));
        }
        return Ok(Complex::real(real_pair(&z.real, precision, run)?.0));
    }
    settle(
        complex_pair(z, precision, run)
            .map(|pair| pair.0)
            .map_err(Error::from),
    )
}

pub(super) fn cosh(z: &Complex, precision: u64, run: &Run) -> std::result::Result<Complex, Error> {
    if is_real(z) {
        return Ok(Complex::real(real_pair(&z.real, precision, run)?.1));
    }
    settle(
        complex_pair(z, precision, run)
            .map(|pair| pair.1)
            .map_err(Error::from),
    )
}

fn complex_pair(z: &Complex, precision: u64, run: &Run) -> Result<(Complex, Complex)> {
    let working = precision + GUARD;
    let (sinh, cosh) = real_pair(&z.real, working, run)?;
    let (sin, cos) = super::fast_trigonometric::evaluate(&z.imaginary, working, run)?;
    Ok((
        Complex {
            real: sinh.multiply(&cos, working, run)?,
            imaginary: cosh.multiply(&sin, working, run)?,
        },
        Complex {
            real: cosh.multiply(&cos, working, run)?,
            imaginary: sinh.multiply(&sin, working, run)?,
        },
    ))
}

pub(super) fn tanh(z: &Complex, precision: u64, run: &Run) -> std::result::Result<Complex, Error> {
    // Reuse the retained saturation bound when the real component is
    // already that far out (no exponential in those branches).
    let x = &z.real;
    let m = x.midpoint().abs();
    let r = x.radius();
    let saturation = Dyadic::from_integer(&Integer::from_u64(precision + GUARD));
    if is_real(z) {
        if m >= saturation {
            return super::hyperbolic::tanh(z, precision, run);
        }
        if let Some(value) = odd_near_zero(x, precision, run)? {
            return Ok(Complex::real(value));
        }
        let work = precision + GUARD + relative_bits(&m, precision);
        let growth = fast_exponential::evaluate(
            &Ball::from_dyadic(m.multiply_by_power_of_two(1)?),
            work,
            run,
        )?;
        let value = growth
            .subtract(&one(), work)?
            .divide(&growth.add(&one(), work)?, work, run)?;
        let value = if x.midpoint().is_negative() {
            value.negate()
        } else {
            value
        };
        if r.is_zero() {
            return Ok(Complex::real(value));
        }
        // sech²(t) <= 4 e^(-2|t|) <= 12 / e^(2|m|) for |t-m| <= 1/2.
        let slope = if *r > Dyadic::power_of_two(-1) {
            Dyadic::ONE
        } else {
            super::intervals::check(&growth)?;
            quotient_up(
                &Dyadic::from_integer(&Integer::from_i64(12)),
                &lower(&growth)?,
                run,
            )?
            .min(Dyadic::ONE)
        };
        return Ok(Complex::real(spread(value, r, &slope, run)?));
    }
    if m.subtract(r)? >= saturation {
        return super::hyperbolic::tanh(z, precision, run);
    }
    settle(complex_tanh(z, precision, run).map_err(Error::from))
}

fn complex_tanh(z: &Complex, precision: u64, run: &Run) -> Result<Complex> {
    let work = precision + GUARD;
    let (sh, ch) = real_pair(&scale(&z.real, 1)?, work, run)?;
    let (sin, cos) = super::fast_trigonometric::evaluate(&scale(&z.imaginary, 1)?, work, run)?;
    let denominator = ch.add(&cos, work)?;
    if denominator.contains_zero() {
        return Err(ArithmeticError::NotDetermined);
    }
    Ok(Complex {
        real: sh.divide(&denominator, work, run)?,
        imaginary: sin.divide(&denominator, work, run)?,
    })
}
