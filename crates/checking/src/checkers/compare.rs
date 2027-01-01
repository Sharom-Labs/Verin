//! Comparing values at a point: exactly when both are exact, otherwise as
//! boxes. Boxes can prove two values different (they are disjoint), never
//! equal: overlapping narrow boxes are only consistent with equality.

use std::cmp::Ordering;

use verin_arithmetic::{Ball, Dyadic};
use verin_execution::Run;
use verin_kernel::Error;

use super::boxes::ComplexBox;
use super::evaluate::Evaluation;

/// How two defined values compare.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Agreement {
    /// Exactly equal.
    Equal,
    /// Certainly different: unequal exact values, or disjoint boxes.
    Different,
    /// The boxes overlap and are narrow (see [`narrow`]): equal to the
    /// working precision.
    Consistent,
    /// The boxes overlap but are too wide to say much; more precision may
    /// decide.
    Undecided,
}

/// `value` as a box at `precision`; `None` unless it is a value.
pub(crate) fn boxed(
    value: &Evaluation,
    precision: u64,
    run: &Run,
) -> Result<Option<ComplexBox>, Error> {
    Ok(match value {
        Evaluation::Value(exact) => Some(ComplexBox::exact(exact, precision, run)?),
        Evaluation::Approximate(approximate) => Some(approximate.clone()),
        _ => None,
    })
}

/// Compares two values (each `Value` or `Approximate`).
pub(crate) fn agreement(
    left: &Evaluation,
    right: &Evaluation,
    precision: u64,
    run: &Run,
) -> Result<Agreement, Error> {
    if let (Evaluation::Value(left), Evaluation::Value(right)) = (left, right) {
        return Ok(if left == right {
            Agreement::Equal
        } else {
            Agreement::Different
        });
    }
    let (Some(left), Some(right)) = (boxed(left, precision, run)?, boxed(right, precision, run)?)
    else {
        return Ok(Agreement::Undecided);
    };
    // The difference box holds every difference of points of the two
    // boxes, so it excluding zero proves the values different.
    let difference = left.subtract(&right, precision)?;
    if !difference.real.contains_zero() || !difference.imaginary.contains_zero() {
        return Ok(Agreement::Different);
    }
    Ok(if narrow(&difference, &left, &right, precision) {
        Agreement::Consistent
    } else {
        Agreement::Undecided
    })
}

/// Whether the difference box is within `2^-(precision/2)` of zero,
/// relative to the larger of the values (and at least one).
fn narrow(difference: &ComplexBox, left: &ComplexBox, right: &ComplexBox, precision: u64) -> bool {
    let scale = [left, right]
        .iter()
        .flat_map(|value| [value.real.midpoint(), value.imaginary.midpoint()])
        .map(magnitude_exponent)
        .max()
        .unwrap_or(0)
        .max(0);
    let tolerance = Dyadic::power_of_two(scale.saturating_sub((precision / 2) as i64));
    *difference.real.radius() <= tolerance && *difference.imaginary.radius() <= tolerance
}

/// `e` with `|value| < 2^e`; zero for zero.
fn magnitude_exponent(value: &Dyadic) -> i64 {
    if value.is_zero() {
        return 0;
    }
    value
        .exponent()
        .saturating_add(value.mantissa().bit_length() as i64)
}

/// Bits beyond the working precision kept by the difference in [`order`].
const GUARD_BITS: u64 = 64;

/// Orders two real values; `None` when either may be nonreal, or the
/// boxes cannot decide.
pub(crate) fn order(
    left: &Evaluation,
    right: &Evaluation,
    precision: u64,
    run: &Run,
) -> Result<Option<Ordering>, Error> {
    if let (Evaluation::Value(left), Evaluation::Value(right)) = (left, right) {
        return Ok((left.is_real() && right.is_real()).then(|| left.real.cmp(&right.real)));
    }
    let (Some(left), Some(right)) = (boxed(left, precision, run)?, boxed(right, precision, run)?)
    else {
        return Ok(None);
    };
    if !left.is_real() || !right.is_real() {
        return Ok(None);
    }
    // The rounded difference, not `Ball::compare` of the two: that adds
    // exactly, which writes out every bit between the exponents, and
    // `exp(10^15)` and 3 have 10^15 of them. The guard bits keep the
    // rounding far below the widths of the boxes.
    let difference = left
        .real
        .subtract(&right.real, precision.saturating_add(GUARD_BITS))?;
    Ok(sign(&difference))
}

/// The sign of a ball: `Some` only when every point agrees.
pub(crate) fn sign(ball: &Ball) -> Option<Ordering> {
    ball.compare(&Ball::from_dyadic(Dyadic::ZERO))
}
