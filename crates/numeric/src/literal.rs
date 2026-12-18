use verin_arithmetic::{Integer, ParseIntegerError, Rational};
use verin_kernel::{Ctx, Error};

use crate::invalid;

fn malformed(parameter: &str) -> Error {
    invalid(
        parameter,
        "give a finite decimal literal such as 0.1 or 1e-5",
    )
}

/// One signed base-ten literal, with an optional signed base-ten exponent.
pub(crate) fn parse(ctx: &Ctx<'_>, text: &str, parameter: &str) -> Result<Rational, Error> {
    let text = text.trim();
    let (coefficient, exponent) = match text.split_once(['e', 'E']) {
        Some((coefficient, exponent)) => {
            let digits = exponent.strip_prefix(['+', '-']).unwrap_or(exponent);
            if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
                return Err(malformed(parameter));
            }
            let exponent = exponent.parse::<i64>().map_err(|_| too_large(parameter))?;
            (coefficient, exponent)
        }
        None => (text, 0),
    };
    let (whole, fraction) = coefficient.split_once('.').unwrap_or((coefficient, ""));
    let unsigned = whole.strip_prefix(['+', '-']).unwrap_or(whole);
    if (unsigned.is_empty() && fraction.is_empty())
        || !unsigned.bytes().all(|byte| byte.is_ascii_digit())
        || !fraction.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(malformed(parameter));
    }
    let fraction = fraction.trim_end_matches('0');
    let mut coefficient = String::with_capacity(whole.len() + fraction.len() + 1);
    coefficient.push_str(whole);
    if unsigned.is_empty() {
        coefficient.push('0');
    }
    coefficient.push_str(fraction);
    let coefficient =
        Integer::parse_decimal(&coefficient, ctx.run()).map_err(|error| match error {
            ParseIntegerError::Malformed { .. } => malformed(parameter),
            ParseIntegerError::Interrupted(interrupt) => interrupt.into(),
        })?;
    if coefficient.is_zero() {
        return Ok(Rational::ZERO);
    }
    let scale = exponent
        .checked_sub(fraction.len() as i64)
        .ok_or_else(|| too_large(parameter))?;
    if scale == 0 {
        return Ok(Rational::from_integer(coefficient));
    }
    // Bound the output induced by a tiny exponent spelling before allocation.
    let places = scale.unsigned_abs();
    if places > 1_000_000 {
        return Err(too_large(parameter));
    }
    let factor = Integer::from_i64(10).power(places as u32, ctx.run())?;
    if scale < 0 {
        Ok(Rational::new(coefficient, factor, ctx.run())?)
    } else {
        Ok(Rational::from_integer(
            coefficient.multiply(&factor, ctx.run())?,
        ))
    }
}

fn too_large(parameter: &str) -> Error {
    invalid(
        parameter,
        "the decimal exponent exceeds the supported range",
    )
}
