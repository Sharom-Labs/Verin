//! Reuse the inverse-function branch and interval formulas with the fast
//! numerical primitives. The original modules (and their callees) remain
//! the entry points for extraction, with no runtime dispatch in their call
//! graph. Only the enclosure hooks choose between the two instantiations.

#![allow(
    clippy::duplicate_mod,
    reason = "the extracted and runtime formulas are deliberately instantiated with different primitives"
)]

use verin_arithmetic::Dyadic;
use verin_execution::Run;
use verin_kernel::Error;

use self::intervals::{settle, times_i, times_minus_i};
use super::balls::{GUARD, exact, scale};
use super::complex::Complex;
use super::{balls, complex, constants, near_zero};

mod intervals {
    pub(super) use super::super::fast_root::positive_root as root;
    pub(super) use super::super::intervals::*;

    use verin_arithmetic::Ball;
    use verin_execution::Run;

    pub(super) fn log_positive(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
        super::super::fast_logarithm::positive(x, precision, run)
    }
}

mod inverse_tangent {
    pub(super) use super::super::fast_atan::atan as inverse_tangent;
}

mod point_angle {
    pub(super) use super::super::fast_atan::angle as point_angle;
}

mod square_root {
    pub(super) use super::super::fast_root::complex as square_root;
}

#[path = "inverse_hyperbolic.rs"]
mod inverse_hyperbolic;
#[path = "inverse_hyperbolic_tangent.rs"]
mod inverse_hyperbolic_tangent;
#[path = "inverse_trigonometric.rs"]
mod inverse_trigonometric;

pub(super) use inverse_hyperbolic::{arcosh, arsinh};
pub(super) use inverse_trigonometric::{arccos, arcsin};

pub(super) fn arctan(z: &Complex, precision: u64, run: &Run) -> Result<Complex, Error> {
    if let Some(value) = settle(short_artanh(&times_i(z), precision, run).map_err(Error::from))? {
        return Ok(times_minus_i(&value));
    }
    inverse_hyperbolic_tangent::arctan(z, precision, run)
}

pub(super) fn artanh(z: &Complex, precision: u64, run: &Run) -> Result<Complex, Error> {
    if let Some(value) = settle(short_artanh(z, precision, run).map_err(Error::from))? {
        return Ok(value);
    }
    inverse_hyperbolic_tangent::artanh(z, precision, run)
}

/// At short exact nonreal points, use the exact norm ratio and one angle
/// instead of rounding the norm ratio and computing two angles. Each
/// factor (1+z) and conj(1-z) lies in the same open half-plane as z;
/// their product has imaginary part 2y in that half-plane too. Thus the
/// sum of the principal angles is already principal (no extra turn).
fn short_artanh(z: &Complex, precision: u64, run: &Run) -> intervals::Result<Option<Complex>> {
    if precision < 16_384 || !z.real.is_exact() || !z.imaginary.is_exact() {
        return Ok(None);
    }
    let (x, y) = (z.real.midpoint(), z.imaginary.midpoint());
    if x.is_zero()
        || y.is_zero()
        || [x, y]
            .iter()
            .any(|m| m.mantissa().bit_length() > 8 || !(-8..=8).contains(&m.exponent()))
    {
        return Ok(None);
    }
    let working = precision + GUARD;
    let plus = Dyadic::ONE.add(x)?;
    let minus = Dyadic::ONE.subtract(x)?;
    let ys = y.multiply(y, run)?;
    let a = plus.multiply(&plus, run)?.add(&ys)?;
    let b = minus.multiply(&minus, run)?.add(&ys)?;
    let Some(real) = super::fast_logarithm::short_ratio(&a, &b, working, run)? else {
        return Ok(None);
    };
    let re = Dyadic::ONE.subtract(&x.multiply(x, run)?)?.subtract(&ys)?;
    let im = y.multiply_by_power_of_two(1)?;
    let angle = super::fast_atan::angle(&exact(im), &exact(re), working, run)?;
    Ok(Some(Complex {
        real: scale(&real, -2)?,
        imaginary: scale(&angle, -1)?,
    }))
}
