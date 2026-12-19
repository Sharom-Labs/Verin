//! Enclosure hooks of the inverse trigonometric and hyperbolic functions.
//!
//! Their algorithms form exact ends of balls (`m ± r`) and differences such
//! as `x - 1`, so a box whose parts are astronomically large or whose
//! radius is astronomically far in size from its midpoint (beyond
//! `2^(2^20)` either way) is refused as undecidable rather than spelled out
//! in millions of bits.

use verin_arithmetic::{ArithmeticError, Ball};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::balls::top;
use super::complex::Complex;
use super::{
    decode, encode, fast_inverse, hyperbolic, invalid, inverse_hyperbolic,
    inverse_hyperbolic_tangent, inverse_trigonometric, point_angle, precision,
};

/// Sizes beyond `2^(2^20)` (and gaps between midpoint and radius beyond
/// `2^20` bits) are refused.
const SIZE_LIMIT: i64 = 1 << 20;

fn ordinary_ball(ball: &Ball) -> bool {
    // Reject before adding the mantissa length to a possibly maximal exponent.
    if ball.midpoint().exponent() > SIZE_LIMIT || ball.radius().exponent() > SIZE_LIMIT {
        return false;
    }
    let middle = top(ball.midpoint());
    if !ball.midpoint().is_zero() && middle.abs() > SIZE_LIMIT {
        return false;
    }
    if ball.radius().is_zero() {
        return true;
    }
    let radius = top(ball.radius());
    if radius.abs() > SIZE_LIMIT {
        return false;
    }
    ball.midpoint().is_zero() || (middle - radius).abs() <= SIZE_LIMIT
}

fn ordinary(z: &Complex) -> Result<(), Error> {
    if ordinary_ball(&z.real) && ordinary_ball(&z.imaginary) {
        Ok(())
    } else {
        Err(Error::from(ArithmeticError::NotDetermined))
    }
}

type Unary = fn(&Complex, u64, &Run) -> Result<Complex, Error>;

fn inverse(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    retained: Unary,
    fast: Unary,
) -> Result<Value, Error> {
    unary(ctx, arguments, |z, bits, run| {
        if bits >= super::fast_atan::THRESHOLD {
            fast(z, bits, run)
        } else {
            retained(z, bits, run)
        }
    })
}

/// The precision and one box in, one box out.
fn unary(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    function: impl FnOnce(&Complex, u64, &Run) -> Result<Complex, Error>,
) -> Result<Value, Error> {
    let bits = precision(arguments.first())?;
    let [_, argument] = arguments else {
        return Err(invalid("expected the precision and one argument"));
    };
    let z = decode(argument)?;
    ordinary(&z)?;
    Ok(encode(&function(&z, bits, ctx.run())?))
}

// Runtime dispatch is intentionally outside the extracted kernel modules.
pub(super) fn exp(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    if super::intervals::is_real(z)
        && let Some(value) = super::short_fixed::exp(&z.real, bits, run)?
    {
        return Ok(Complex::real(value));
    }
    super::complex::exp(z, bits, run)
}

pub(super) fn log(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    if super::intervals::is_real(z)
        && let Some(value) = super::short_fixed::log(&z.real, bits, run)?
    {
        return Ok(Complex::real(value));
    }
    super::complex::log(z, bits, run)
}

fn circular_inverse(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    short: impl FnOnce(&Ball, u64, &Run) -> Result<Option<Ball>, ArithmeticError>,
    retained: Unary,
    fast: Unary,
) -> Result<Value, Error> {
    unary(ctx, arguments, |z, bits, run| {
        if super::intervals::is_real(z)
            && let Some(value) = short(&z.real, bits, run)?
        {
            return Ok(Complex::real(value));
        }
        if bits >= super::fast_atan::THRESHOLD {
            fast(z, bits, run)
        } else {
            retained(z, bits, run)
        }
    })
}

pub(crate) fn arcsin(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    circular_inverse(
        ctx,
        arguments,
        |x, bits, run| super::short_fixed::sin_cos(x, bits, false, run),
        inverse_trigonometric::arcsin,
        fast_inverse::arcsin,
    )
}

pub(crate) fn arccos(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    circular_inverse(
        ctx,
        arguments,
        |x, bits, run| super::short_fixed::sin_cos(x, bits, true, run),
        inverse_trigonometric::arccos,
        fast_inverse::arccos,
    )
}

pub(crate) fn arctan(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    circular_inverse(
        ctx,
        arguments,
        |x, bits, run| super::short_fixed::angle(x, &super::balls::one(), bits, run),
        inverse_hyperbolic_tangent::arctan,
        fast_inverse::arctan,
    )
}

/// `arctan(x=x, y=y)`: the precision and two boxes.
pub(crate) fn arctan_xy(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let bits = precision(arguments.first())?;
    let [_, x, y] = arguments else {
        return Err(invalid("expected the precision and two arguments"));
    };
    let (y, x) = (decode(y)?, decode(x)?);
    ordinary(&y)?;
    ordinary(&x)?;
    if super::intervals::is_real(&x)
        && super::intervals::is_real(&y)
        && let Some(value) = super::short_fixed::angle(&y.real, &x.real, bits, ctx.run())?
    {
        return Ok(encode(&Complex::real(value)));
    }
    let value = if bits >= super::fast_atan::THRESHOLD
        && super::intervals::is_real(&x)
        && super::intervals::is_real(&y)
        && !(super::intervals::is_zero(&x.real) && super::intervals::is_zero(&y.real))
    {
        Complex::real(super::fast_atan::angle(
            &y.real,
            &x.real,
            bits + super::balls::GUARD,
            ctx.run(),
        )?)
    } else {
        point_angle::arctan_xy(&x, &y, bits, ctx.run())?
    };
    Ok(encode(&value))
}

pub(crate) fn sinh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, |z, bits, run| {
        if let Some((sine, _)) = super::short_series::complex_pair(z, bits, false, run)? {
            return Ok(sine);
        }
        if bits >= super::fast_exponential::THRESHOLD {
            super::fast_hyperbolic::sinh(z, bits, run)
        } else {
            hyperbolic::sinh(z, bits, run)
        }
    })
}

pub(crate) fn cosh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, |z, bits, run| {
        if let Some((_, cosine)) = super::short_series::complex_pair(z, bits, false, run)? {
            return Ok(cosine);
        }
        if bits >= super::fast_exponential::THRESHOLD {
            super::fast_hyperbolic::cosh(z, bits, run)
        } else {
            hyperbolic::cosh(z, bits, run)
        }
    })
}

pub(crate) fn tanh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, |z, bits, run| {
        if let Some(result) = super::short_series::quotient(z, bits, false, run)? {
            return Ok(result);
        }
        if bits >= super::fast_exponential::THRESHOLD {
            super::fast_hyperbolic::tanh(z, bits, run)
        } else {
            hyperbolic::tanh(z, bits, run)
        }
    })
}

pub(crate) fn arsinh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    inverse(
        ctx,
        arguments,
        inverse_hyperbolic::arsinh,
        fast_inverse::arsinh,
    )
}

pub(crate) fn arcosh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    inverse(
        ctx,
        arguments,
        inverse_hyperbolic::arcosh,
        fast_inverse::arcosh,
    )
}

pub(crate) fn artanh(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    inverse(
        ctx,
        arguments,
        inverse_hyperbolic_tangent::artanh,
        fast_inverse::artanh,
    )
}
