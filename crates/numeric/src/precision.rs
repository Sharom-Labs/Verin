use std::cmp::Ordering;

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{Ctx, Error, ErrorKind, Value};

use crate::invalid;

/// The existing elementary-function enclosure hooks accept at most this many bits.
pub(crate) const MAXIMUM: u64 = 100_000;

pub(crate) fn not_reached(message: &str) -> Error {
    Error::new(ErrorKind::PrecisionNotReached, message)
}

pub(crate) struct Precision {
    pub(crate) bits: u64,
    pub(crate) digits: Option<u32>,
}

impl Precision {
    pub(crate) fn of(ctx: &Ctx<'_>, digits: &Value, bits: &Value) -> Result<Self, Error> {
        let read = |name, value: &Value| match value {
            Value::Nothing => Ok(None),
            Value::Integer(number) => match number.to_i64() {
                Some(n) if n > 0 => Ok(Some(n as u64)),
                Some(_) => Err(invalid(name, "precision must be positive")),
                None if number.signum() < 0 => Err(invalid(name, "precision must be positive")),
                None => Err(not_reached(
                    "the requested precision exceeds the supported range",
                )),
            },
            _ => Err(invalid(name, "precision must be an integer")),
        };
        if !matches!(digits, Value::Nothing) && !matches!(bits, Value::Nothing) {
            return Err(invalid("digits", "give digits or bits, not both"));
        }
        let digits = read("digits", digits)?;
        let bits = read("bits", bits)?;
        let (bits, digits) = if let Some(digits) = digits {
            // 10^n needs more than 3n bits. Bound the integer before building it.
            if digits > MAXIMUM / 3 {
                return Err(not_reached(
                    "the requested precision exceeds the supported range",
                ));
            }
            let digits = digits as u32;
            let bits = Integer::from_i64(10).power(digits, ctx.run())?.bit_length();
            (bits, Some(digits))
        } else {
            (
                bits.unwrap_or(u64::from(ctx.settings().precision_bits)),
                None,
            )
        };
        if !(1..=MAXIMUM).contains(&bits) {
            return Err(not_reached(
                "the requested precision exceeds the supported range",
            ));
        }
        Ok(Self { bits, digits })
    }
}

/// Round a rational to `digits` significant decimal digits (ties to even),
/// using integer arithmetic at the decimal boundary, including decade carries.
pub(crate) fn decimal(ctx: &Ctx<'_>, value: &Rational, digits: u32) -> Result<Rational, Error> {
    if value.is_zero() {
        return Ok(Rational::ZERO);
    }
    let (integer, _, unit) = decimal_rounding(ctx, value, digits)?;
    Ok(unit.multiply(&Rational::from_integer(integer), ctx.run())?)
}

pub(crate) fn decimal_parts(
    ctx: &Ctx<'_>,
    value: &Rational,
    digits: u32,
) -> Result<(Integer, i64), Error> {
    let (integer, exponent, _) = decimal_rounding(ctx, value, digits)?;
    Ok((integer, exponent))
}

fn decimal_rounding(
    ctx: &Ctx<'_>,
    value: &Rational,
    digits: u32,
) -> Result<(Integer, i64, Rational), Error> {
    if value.is_zero() {
        return Ok((Integer::ZERO, 0, Rational::ONE));
    }
    let positive = value.abs();
    let numerator_digits = positive.numerator().to_decimal().len() as i64;
    let denominator_digits = positive.denominator().to_decimal().len() as i64;
    let ten = Rational::from_integer(Integer::from_i64(10));
    let mut decade = numerator_digits - denominator_digits;
    if positive < ten.power(decade, ctx.run())? {
        decade -= 1;
    }
    let exponent = decade + 1 - i64::from(digits);
    let unit = ten.power(exponent, ctx.run())?;
    let scaled = positive.divide(&unit, ctx.run())?;
    let mut integer = nearest_integer(ctx, &scaled)?;
    if value.signum() < 0 {
        integer = integer.negate();
    }
    Ok((integer, exponent, unit))
}

/// Round a nonnegative rational directly to an integer, ties to even.
pub(crate) fn nearest_integer(ctx: &Ctx<'_>, scaled: &Rational) -> Result<Integer, Error> {
    let (mut integer, remainder) = scaled
        .numerator()
        .divide_floor(scaled.denominator(), ctx.run())?;
    let twice = remainder.add(&remainder);
    let two = Integer::from_i64(2);
    if twice > *scaled.denominator()
        || (twice.cmp(scaled.denominator()) == Ordering::Equal
            && !integer.divide_floor(&two, ctx.run())?.1.is_zero())
    {
        integer = integer.add(&Integer::ONE);
    }
    Ok(integer)
}
