//! Odd functions very near zero, with no series at all.
//!
//! For `f` one of `sinh`, `tanh`, `arcsin`, `arctan`, `arsinh`, `artanh`
//! and `|x| <= 1/2`: `|f(x) - x| <= |x|³` (the cubic terms are `x³/6`,
//! `x³/3`, `x³/6`, `x³/3`, `x³/6`, `x³/3`, and the rest is smaller), and
//! `|f'(x)| <= 1 + 2x²` (`cosh x <= 1 + x²`, `(1 - x²)^(-1/2) <= 1 + x²`,
//! `1 / (1 - x²) <= 1 + 2x²`, the others at most one). So over a ball
//! `m ± r` with `M = |m| + r`, `f` lies in `m ± (|m|³ + r (1 + 2M²))`,
//! which is within `2^-(precision + GUARD)` of `x` relatively once `M² <=
//! 2^-(precision + GUARD)`.

use verin_arithmetic::{Ball, Dyadic};
use verin_execution::Run;

use super::balls::{GUARD, top, zero};
use super::intervals::{Result, magnitude, spread};

/// The enclosure of the odd function over `x` when `x` is that near zero.
pub(crate) fn odd_near_zero(x: &Ball, precision: u64, run: &Run) -> Result<Option<Ball>> {
    let largest = magnitude(x)?;
    if largest.is_zero() {
        return Ok(Some(zero()));
    }
    // M < 2^size, so M² < 2^(2 size).
    let size = top(&largest);
    let limit = (precision + GUARD) as i64;
    if 2 * size > -limit {
        return Ok(None);
    }
    let m = x.midpoint();
    let cube = if m.is_zero() {
        Dyadic::ZERO
    } else {
        Dyadic::power_of_two(3 * top(m))
    };
    let slope = Dyadic::ONE.add(&Dyadic::power_of_two(2 * size + 1))?;
    let center = Ball::new(m.clone(), &cube)?;
    Ok(Some(spread(center, x.radius(), &slope, run)?))
}
