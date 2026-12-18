//! Outward-rounded radius arithmetic at the radius precision.

use std::cmp::Ordering;

use verin_execution::Run;

use super::RADIUS_PRECISION;
use crate::{ArithmeticError, Dyadic, Rounding};

/// The value rounded up.
pub(crate) fn upper(value: &Dyadic) -> Result<Dyadic, ArithmeticError> {
    Ok(value
        .round(RADIUS_PRECISION, Rounding::TowardPositiveInfinity)?
        .0)
}

/// `|value|` rounded up.
pub(crate) fn magnitude_upper(value: &Dyadic) -> Result<Dyadic, ArithmeticError> {
    upper(&value.abs())
}

/// `|value|` rounded down.
pub(crate) fn magnitude_lower(value: &Dyadic) -> Result<Dyadic, ArithmeticError> {
    Ok(value
        .abs()
        .round(RADIUS_PRECISION, Rounding::TowardNegativeInfinity)?
        .0)
}

/// `left + right` rounded up.
pub(crate) fn add_upper(left: &Dyadic, right: &Dyadic) -> Result<Dyadic, ArithmeticError> {
    Ok(left
        .add_rounded(right, RADIUS_PRECISION, Rounding::TowardPositiveInfinity)?
        .0)
}

/// `left - right` rounded down.
pub(crate) fn subtract_lower(left: &Dyadic, right: &Dyadic) -> Result<Dyadic, ArithmeticError> {
    Ok(left
        .subtract_rounded(right, RADIUS_PRECISION, Rounding::TowardNegativeInfinity)?
        .0)
}

/// `left * right` rounded up.
pub(crate) fn multiply_upper(
    left: &Dyadic,
    right: &Dyadic,
    run: &Run,
) -> Result<Dyadic, ArithmeticError> {
    Ok(left
        .multiply_rounded(
            right,
            RADIUS_PRECISION,
            Rounding::TowardPositiveInfinity,
            run,
        )?
        .0)
}

/// `left * right` rounded down.
pub(crate) fn multiply_lower(
    left: &Dyadic,
    right: &Dyadic,
    run: &Run,
) -> Result<Dyadic, ArithmeticError> {
    Ok(left
        .multiply_rounded(
            right,
            RADIUS_PRECISION,
            Rounding::TowardNegativeInfinity,
            run,
        )?
        .0)
}

/// `left / right` rounded up.
pub(crate) fn divide_upper(
    left: &Dyadic,
    right: &Dyadic,
    run: &Run,
) -> Result<Dyadic, ArithmeticError> {
    Ok(left
        .divide_rounded(
            right,
            RADIUS_PRECISION,
            Rounding::TowardPositiveInfinity,
            run,
        )?
        .0)
}

/// A bound on the error of a rounded midpoint: zero when exact, otherwise
/// one unit in the last place of the result, `2^(top - precision)`. (The
/// exact value lies in the result's binade or the one below, where units in
/// the last place are no larger.)
pub(crate) fn rounding_error(
    rounded: &Dyadic,
    direction: Ordering,
    precision: u64,
) -> Result<Dyadic, ArithmeticError> {
    match direction {
        Ordering::Equal => Ok(Dyadic::ZERO),
        Ordering::Less | Ordering::Greater => {
            let exponent = rounded.exponent() as i128 + rounded.mantissa().bit_length() as i128
                - precision as i128;
            if exponent < i64::MIN as i128 || exponent > i64::MAX as i128 {
                return Err(ArithmeticError::ExponentOutOfRange);
            }
            Ok(Dyadic::power_of_two(exponent as i64))
        }
    }
}
