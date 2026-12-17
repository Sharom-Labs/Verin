//! Enclosures of the complex-component functions under
//! [`crate::ENCLOSURE`], in the same calling convention as the other
//! functions' (a precision, then one complex box of eight integers; one box
//! out). `conjugate`, `real_part`, and `imaginary_part` are exact on the
//! box; `abs` is `√(re² + im²)` on balls (the sum of squares clamped to
//! nonnegative values, so a box around zero still has a root); `sign` is
//! the box divided by its magnitude, `phase` the imaginary part of `log`
//! (both refuse boxes touching zero; `phase` also boxes crossing the
//! negative real axis).

use cedar_arithmetic::{Ball, Dyadic, Integer};
use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, PropertyValue, Value};

/// A complex box: real and imaginary balls.
struct Complex {
    real: Ball,
    imaginary: Ball,
}

fn invalid(message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "arguments".into(),
        },
        format!("enclosure: {message}"),
    )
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

/// The precision and the one argument box.
fn decode(arguments: &[Value]) -> Result<(u64, Complex), Error> {
    let [Value::Integer(bits), Value::List(parts)] = arguments else {
        return Err(invalid("expected the precision and one argument"));
    };
    let bits = bits
        .to_i64()
        .filter(|bits| (1..=100_000).contains(bits))
        .ok_or_else(|| invalid("the precision must be 1 to 100,000 bits"))?;
    if parts.len() != 8 {
        return Err(invalid("an argument is a list of eight integers"));
    }
    Ok((
        bits as u64,
        Complex {
            real: ball(&parts[..4])?,
            imaginary: ball(&parts[4..])?,
        },
    ))
}

fn encode_ball(ball: &Ball, out: &mut Vec<Value>) {
    for dyadic in [ball.midpoint(), ball.radius()] {
        out.push(Value::Integer(dyadic.mantissa().clone()));
        out.push(Value::Integer(Integer::from_i64(dyadic.exponent())));
    }
}

fn encode(real: &Ball, imaginary: &Ball) -> Value {
    let mut parts = Vec::with_capacity(8);
    encode_ball(real, &mut parts);
    encode_ball(imaginary, &mut parts);
    Value::List(parts)
}

fn zero() -> Ball {
    Ball::from_dyadic(Dyadic::ZERO)
}

fn not_reached() -> Error {
    Error::new(
        ErrorKind::PrecisionNotReached,
        "enclosure: the box touches zero",
    )
}

/// `[0, upper]` for a ball whose lower end may dip below zero although
/// every value it stands for is nonnegative.
fn clamp_nonnegative(x: Ball) -> Result<Ball, Error> {
    let lower = x.midpoint().subtract(x.radius())?;
    if !lower.is_negative() {
        return Ok(x);
    }
    let half = x.midpoint().add(x.radius())?.multiply_by_power_of_two(-1)?;
    Ok(Ball::new(half.clone(), &half)?)
}

/// `|z|` at `bits` bits (plus guard bits for the squares).
fn magnitude_ball(ctx: &Ctx<'_>, z: &Complex, bits: u64) -> Result<Ball, Error> {
    let run = ctx.run();
    let working = bits + 8;
    let real = z.real.multiply(&z.real, working, run)?;
    let imaginary = z.imaginary.multiply(&z.imaginary, working, run)?;
    let square = clamp_nonnegative(real.add(&imaginary, working)?)?;
    Ok(square.square_root(bits, run)?)
}

pub(crate) fn magnitude(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (bits, z) = decode(arguments)?;
    Ok(encode(&magnitude_ball(ctx, &z, bits)?, &zero()))
}

pub(crate) fn conjugate(_ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (_, z) = decode(arguments)?;
    Ok(encode(&z.real, &z.imaginary.negate()))
}

pub(crate) fn real_part(_ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (_, z) = decode(arguments)?;
    Ok(encode(&z.real, &zero()))
}

pub(crate) fn imaginary_part(_ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (_, z) = decode(arguments)?;
    Ok(encode(&z.imaginary, &zero()))
}

pub(crate) fn sign(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (bits, z) = decode(arguments)?;
    let exact_zero = |b: &Ball| b.midpoint().is_zero() && b.radius().is_zero();
    if exact_zero(&z.real) && exact_zero(&z.imaginary) {
        return Ok(encode(&zero(), &zero()));
    }
    if z.real.contains_zero() && z.imaginary.contains_zero() {
        return Err(not_reached());
    }
    let run = ctx.run();
    let working = bits + 8;
    let magnitude = magnitude_ball(ctx, &z, working)?;
    if magnitude.contains_zero() {
        return Err(not_reached());
    }
    let real = z.real.divide(&magnitude, bits, run)?;
    let imaginary = z.imaginary.divide(&magnitude, bits, run)?;
    Ok(encode(&real, &imaginary))
}

/// The imaginary part of `log`'s enclosure, through the hook `log`
/// registered (the public enclosure contract, not its internals).
pub(crate) fn phase(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let hook = ctx
        .registry()
        .property_key(crate::ENCLOSURE)
        .and_then(|key| ctx.property(BuiltinFunction::Log.id(), key));
    let Some(PropertyValue::Native(log)) = hook else {
        return Err(invalid("log has no enclosure"));
    };
    match log(ctx, arguments)? {
        Value::List(parts) if parts.len() == 8 => Ok(encode(&ball(&parts[4..])?, &zero())),
        _ => Err(invalid("log returned something other than a box")),
    }
}
