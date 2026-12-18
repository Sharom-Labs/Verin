use verin_arithmetic::{Integer, ParseIntegerError, Rational};
use verin_kernel::{Ctx, Error};

use crate::invalid;

/// One signed base-ten literal. The denominator is a power of ten, never a
/// rounded host float. Trailing fractional zeros need not be allocated.
pub(crate) fn parse(ctx: &Ctx<'_>, text: &str) -> Result<Rational, Error> {
    fn malformed() -> Error {
        invalid("text", "give a decimal literal such as exact(\"0.1\")")
    }
    fn integer(ctx: &Ctx<'_>, text: &str) -> Result<Integer, Error> {
        Integer::parse_decimal(text, ctx.run()).map_err(|error| match error {
            ParseIntegerError::Malformed { .. } => malformed(),
            ParseIntegerError::Interrupted(interrupt) => interrupt.into(),
        })
    }
    let Some((whole, fraction)) = text.split_once('.') else {
        return integer(ctx, text).map(Rational::from_integer);
    };
    let unsigned = whole.strip_prefix(['+', '-']).unwrap_or(whole);
    if (unsigned.is_empty() && fraction.is_empty())
        || !unsigned.bytes().all(|byte| byte.is_ascii_digit())
        || !fraction.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(malformed());
    }
    let fraction = fraction.trim_end_matches('0');
    let exponent = u32::try_from(fraction.len())
        .map_err(|_| invalid("text", "the fractional part is too long"))?;
    let mut coefficient = String::with_capacity(whole.len() + fraction.len() + 1);
    coefficient.push_str(whole);
    if unsigned.is_empty() {
        coefficient.push('0');
    }
    coefficient.push_str(fraction);
    let coefficient = integer(ctx, &coefficient)?;
    if exponent == 0 {
        return Ok(Rational::from_integer(coefficient));
    }
    let denominator = Integer::from_i64(10).power(exponent, ctx.run())?;
    Ok(Rational::new(coefficient, denominator, ctx.run())?)
}
