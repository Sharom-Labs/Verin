//! The enclosure hooks registered under [`crate::ENCLOSURE`], and their
//! calling convention: a precision and complex boxes as integers in, one
//! complex box as integers out.

mod airy;
mod balls;
mod bessel;
mod bessel_composed;
mod beta;
mod chudnovsky;
mod complete_gamma;
mod complex;

mod constants;
mod dyadic_series;
mod elliptic;
mod error_functions;
mod euler_maclaurin;
mod hypergeometric;
mod jacobi;
mod lambert;
mod lerch;

mod dilogarithm;
mod exponential;
mod fast_atan;
mod fast_constants;
mod fast_exponential;
mod fast_hyperbolic;
mod fast_inverse;
mod fast_logarithm;
mod fast_quotient;
mod fast_root;
mod fast_series;
mod fast_trigonometric;
mod fixed;
mod gamma;
mod hooks;
mod hyperbolic;
mod integrals;
mod intervals;
mod inverse_hyperbolic;
mod inverse_hyperbolic_tangent;
mod inverse_tangent;
mod inverse_trigonometric;
mod limbs;
mod logarithm;
mod near_zero;
mod oscillatory_integrals;
pub(crate) mod parts;
mod point_angle;
mod polylog;
mod seeded_constants;
mod series_multiply;
mod short_fixed;
mod short_series;
pub(crate) mod small_root;
mod square_root;
mod trigonometric;
mod zeta;

pub(crate) use polylog::{polylog, polylog_order_partial};
pub(crate) use zeta::{order_partial as zeta_order_partial, zeta_function};

use std::sync::Mutex;

use verin_arithmetic::{Ball, Dyadic, Integer};
use verin_kernel::{Ctx, Error, ErrorKind, Value};

pub(crate) use airy::{airy_ai, airy_bi};
pub(crate) use bessel::{
    bessel_first_kind, bessel_second_kind, cylindrical_i_order, cylindrical_j_order,
    cylindrical_k_order, cylindrical_y_order, hankel_first_order, hankel_second_order,
    modified_bessel_first_kind, modified_bessel_second_kind, spherical_j_order, spherical_y_order,
};
pub(crate) use bessel_composed::{
    hankel_first_kind, hankel_second_kind, spherical_bessel_first_kind,
    spherical_bessel_second_kind,
};
pub(crate) use beta::{beta_function, beta_incomplete, beta_incomplete_regularized};
pub(crate) use complete_gamma::{gamma_function, log_gamma, polygamma};
use complex::Complex;
pub(crate) use elliptic::{
    elliptic_integral_first_kind, elliptic_integral_second_kind, elliptic_integral_third_kind,
    elliptic_third_partial,
};
pub(crate) use hypergeometric::{appell_f1, hypergeometric};
pub(crate) use jacobi::{jacobi_amplitude, jacobi_cn, jacobi_dn, jacobi_sn};
pub(crate) use lambert::lambert_w;
pub(crate) use lerch::{lerch_order_partial, lerch_transcendent};

pub(crate) use error_functions::{
    complementary_error_function, error_function, imaginary_error_function,
};
pub(crate) use gamma::{
    gamma_lower, gamma_upper, generalized_exponential_integral, upper_shape_at_integer,
};
pub(crate) use hooks::{
    arccos, arcosh, arcsin, arctan, arctan_xy, arsinh, artanh, cosh, sinh, tanh,
};
pub(crate) use integrals::{
    cosine_integral, exponential_integral, fresnel_cosine, fresnel_sine,
    hyperbolic_cosine_integral, hyperbolic_sine_integral, logarithmic_integral, sine_integral,
};

/// The largest working precision accepted, in bits.
const MAXIMUM_PRECISION: u64 = 100_000;

fn invalid(message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "arguments".into(),
        },
        format!("enclosure: {message}"),
    )
}

fn precision(value: Option<&Value>) -> Result<u64, Error> {
    match value {
        Some(Value::Integer(bits)) => match bits.to_i64() {
            Some(bits) if (1..=MAXIMUM_PRECISION as i64).contains(&bits) => Ok(bits as u64),
            _ => Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "precision".into(),
                },
                format!("enclosure: the precision must be 1 to {MAXIMUM_PRECISION} bits"),
            )),
        },
        _ => Err(invalid("the first argument must be the precision in bits")),
    }
}

fn ball(parts: &[Value]) -> Result<Ball, Error> {
    let [
        Value::Integer(mantissa),
        Value::Integer(exponent),
        Value::Integer(radius_mantissa),
        Value::Integer(radius_exponent),
    ] = parts
    else {
        return Err(invalid("a ball is four integers"));
    };
    let small = |e: &Integer| {
        e.to_i64()
            .ok_or_else(|| invalid("an exponent is too large"))
    };
    let midpoint = Dyadic::from_parts(mantissa.clone(), small(exponent)?)?;
    let radius = Dyadic::from_parts(radius_mantissa.clone(), small(radius_exponent)?)?;
    Ok(Ball::new(midpoint, &radius)?)
}

fn decode(value: &Value) -> Result<Complex, Error> {
    match value {
        Value::List(parts) if parts.len() == 8 => Ok(Complex {
            real: ball(&parts[..4])?,
            imaginary: ball(&parts[4..])?,
        }),
        _ => Err(invalid("an argument is a list of eight integers")),
    }
}

fn encode_ball(ball: &Ball, out: &mut Vec<Value>) {
    for dyadic in [ball.midpoint(), ball.radius()] {
        out.push(Value::Integer(dyadic.mantissa().clone()));
        out.push(Value::Integer(Integer::from_i64(dyadic.exponent())));
    }
}

fn encode(value: &Complex) -> Value {
    let mut parts = Vec::with_capacity(8);
    encode_ball(&value.real, &mut parts);
    encode_ball(&value.imaginary, &mut parts);
    Value::List(parts)
}

/// Decode the usual unary box or the allocation-free exact point form.
fn unary_input(arguments: &[Value]) -> Result<Complex, Error> {
    let point = |mantissa: &Integer, exponent: &Integer| {
        let exponent = exponent
            .to_i64()
            .ok_or_else(|| invalid("an exponent is too large"))?;
        Ok::<_, Error>(Ball::from_dyadic(Dyadic::from_parts(
            mantissa.clone(),
            exponent,
        )?))
    };
    match arguments {
        [_, argument] => decode(argument),
        [_, Value::Integer(a), Value::Integer(b)] => Ok(Complex::real(point(a, b)?)),
        [
            _,
            Value::Integer(a),
            Value::Integer(b),
            Value::Integer(c),
            Value::Integer(d),
        ] => Ok(Complex {
            real: point(a, b)?,
            imaginary: point(c, d)?,
        }),
        _ => Err(invalid("expected the precision and one argument")),
    }
}

fn unary(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    function: fn(&Complex, u64, &verin_execution::Run) -> Result<Complex, Error>,
) -> Result<Value, Error> {
    let bits = precision(arguments.first())?;
    Ok(encode(&function(
        &unary_input(arguments)?,
        bits,
        ctx.run(),
    )?))
}

fn nullary(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    constant: fn(u64, &verin_execution::Run) -> Result<Complex, Error>,
) -> Result<Value, Error> {
    let bits = precision(arguments.first())?;
    if arguments.len() != 1 {
        return Err(invalid("a constant takes only the precision"));
    }
    Ok(encode(&constant(bits, ctx.run())?))
}

fn real_point_series(
    ctx: &Ctx<'_>,
    args: &[Value],
    mode: short_series::RealSeries,
    fallback: verin_kernel::Implementation,
) -> Result<Value, Error> {
    if let [
        Value::Integer(bits),
        Value::Integer(word),
        Value::Integer(exponent),
    ] = args
        && let (Some(bits @ 1..=61), Some(word), Some(exponent @ -24..=1)) =
            (bits.to_i64(), word.to_i64(), exponent.to_i64())
        && (word == 0 || word & 1 != 0)
        && let Some(cell) = short_series::real_point(word, exponent, bits as u64, mode, ctx.run())?
    {
        return Ok(cell);
    }
    fallback(ctx, args)
}

pub(crate) fn exp_point(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    real_point_series(ctx, args, short_series::RealSeries::Exp, exp)
}

pub(crate) fn sinh_point(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    real_point_series(ctx, args, short_series::RealSeries::Sinh, sinh)
}

pub(crate) fn cosh_point(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    real_point_series(ctx, args, short_series::RealSeries::Cosh, cosh)
}

pub(crate) fn tanh_point(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    real_point_series(ctx, args, short_series::RealSeries::Tanh, tanh)
}

pub(crate) fn sqrt_point(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    if let [
        Value::Integer(bits),
        Value::Integer(word),
        Value::Integer(exponent),
    ] = args
        && let (Some(bits @ 1..=64), Some(word), Some(exponent)) =
            (bits.to_i64(), word.to_i64(), exponent.to_i64())
        && let Some(midpoint) = fast_root::point_cell(word, exponent, bits as u64)
    {
        return Ok(Value::Integer(Integer::from_i64(midpoint)));
    }
    sqrt(ctx, args)
}

pub(crate) fn exp(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, hooks::exp)
}

pub(crate) fn sqrt(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, |z, bits, run| {
        Ok(fast_root::complex(z, bits, run)?)
    })
}

pub(crate) fn log(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, hooks::log)
}

pub(crate) fn sin(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, |z, bits, run| {
        Ok(complex::sine_and_cosine(z, bits, run)?.0)
    })
}

pub(crate) fn cos(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, |z, bits, run| {
        Ok(complex::sine_and_cosine(z, bits, run)?.1)
    })
}

pub(crate) fn tan(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    unary(ctx, arguments, complex::tan)
}

fn short_constant(ctx: &Ctx<'_>, args: &[Value], lower: i64) -> Option<Result<Value, Error>> {
    let [Value::Integer(bits)] = args else {
        return None;
    };
    use seeded_constants::SHORT_SCALE;
    if !(1..=SHORT_SCALE as i64).contains(&bits.to_i64()?) {
        return None;
    }
    Some(ctx.check().map_err(Error::from).map(|()| {
        // The point is between `lower` and `lower+1` on this grid.
        // Emit the ordinary real enclosure without first building a box.
        let e = -(SHORT_SCALE as i64);
        Value::List(
            [lower, e, 1, e, 0, 0, 0, 0]
                .map(|word| Value::Integer(Integer::from_i64(word)))
                .into(),
        )
    }))
}

pub(crate) fn pi(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    short_constant(ctx, arguments, seeded_constants::SHORT_PI)
        .unwrap_or_else(|| nullary(ctx, arguments, complex::constant_pi))
}

pub(crate) fn euler(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    if let Some(short) = short_constant(ctx, arguments, seeded_constants::SHORT_E) {
        return short;
    }
    // Bounded per-precision cache. Keep the lock out of computation so a
    // cancelled worker cannot leave an incomplete enclosure in the cache.
    static CACHE: Mutex<[Option<(u64, Complex)>; 4]> = Mutex::new([const { None }; 4]);
    nullary(ctx, arguments, |bits, run| {
        run.check()?;
        let index = ((bits ^ (bits >> 4)) % 4) as usize;
        if let Some((_, known)) = CACHE.lock().unwrap_or_else(|e| e.into_inner())[index]
            .as_ref()
            .filter(|(precision, _)| *precision == bits)
        {
            return Ok(known.clone());
        }
        let result = complex::constant_euler(bits, run)?;
        CACHE.lock().unwrap_or_else(|e| e.into_inner())[index] = Some((bits, result.clone()));
        Ok(result)
    })
}

/// Compact form of the constant-call protocol: a certified lower grid
/// point counts units of 2^-61, and the next grid point is an upper bound.
fn constant_call(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    lower: i64,
    ordinary: fn(&Ctx<'_>, &[Value]) -> Result<Value, Error>,
) -> Result<Value, Error> {
    let [bits, Value::Expr(_)] = arguments else {
        return Err(invalid("expected the precision and a constant call"));
    };
    if let Value::Integer(bits) = bits
        && bits
            .to_i64()
            .is_some_and(|bits| (1..=seeded_constants::SHORT_SCALE as i64).contains(&bits))
    {
        ctx.check()?;
        return Ok(Value::Integer(Integer::from_i64(lower)));
    }
    ordinary(ctx, std::slice::from_ref(bits))
}

pub(crate) fn pi_call(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    constant_call(ctx, arguments, seeded_constants::SHORT_PI, pi)
}

pub(crate) fn euler_call(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    constant_call(ctx, arguments, seeded_constants::SHORT_E, euler)
}

pub(crate) fn imaginary_unit(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    nullary(ctx, arguments, complex::constant_imaginary_unit)
}
