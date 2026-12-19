//! Shared high-precision real hyperbolic pair used in complex circular
//! and hyperbolic functions.

use verin_arithmetic::Ball;
use verin_execution::Run;

use super::balls::{GUARD, one, relative_bits, scale, zero};
use super::fast_exponential;
use super::fixed::Result;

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
