//! The principal square root of a complex box, `exp(log(w)/2)` with
//! `√0 = 0`: argument in `(-π/2, π/2]`, continuous on the closed upper
//! half-plane, so the negative real axis takes the value from above.
//!
//! For `w = a + bi` with `|w| = √(a² + b²)`: where `a > 0`, `u = √((|w| +
//! a)/2)` and `v = b / 2u`; elsewhere `t = √((|w| - a)/2)` is `|v|`, `v =
//! ±t` with the sign of `b`, and `u = |b| / 2t`. Each form is evaluated in
//! ball arithmetic only where it holds on the whole box, so no cancellation
//! decides a sign. A box with points on the cut and points below it
//! (`a < 0`, `b` reaching both below zero and to zero or above) cannot be
//! decided.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Rounding};
use verin_execution::Run;

use super::balls::{scale, zero};
use super::complex::Complex;
use super::intervals::{
    Result, clamp_nonnegative, is_real, magnitude, negative, nonnegative, positive, root, square,
};

/// The principal square root over the box `w`.
pub(crate) fn square_root(w: &Complex, precision: u64, run: &Run) -> Result<Complex> {
    let (a, b) = (&w.real, &w.imaginary);
    super::intervals::root_input(a)?;
    super::intervals::root_input(b)?;
    if is_real(w) {
        return real_square_root(a, precision, run);
    }
    if positive(a)? {
        let modulus = modulus(a, b, precision, run)?;
        let u = root(&scale(&modulus.add(a, precision)?, -1)?, precision, run)?;
        let v = b.divide(&scale(&u, 1)?, precision, run)?;
        return Ok(Complex {
            real: u,
            imaginary: v,
        });
    }
    let upper_half = nonnegative(b)?;
    let lower_half = negative(b)?;
    if !upper_half && !lower_half {
        // b reaches below zero and to zero or above: the box crosses the cut
        // unless it lies in the closed right half-plane, where it touches
        // only the origin.
        if nonnegative(a)? {
            return near_origin(w, false, run);
        }
        return Err(ArithmeticError::NotDetermined);
    }
    if upper_half && a.contains_zero() && b.contains_zero() {
        return near_origin(w, true, run);
    }
    // |w| - a >= 2|a| > 0 when a < 0, and >= |b| > 0 when b is away from 0.
    let modulus = modulus(a, b, precision, run)?;
    let t = root(
        &scale(&modulus.subtract(a, precision)?, -1)?,
        precision,
        run,
    )?;
    let twice = scale(&t, 1)?;
    if upper_half {
        Ok(Complex {
            real: b.divide(&twice, precision, run)?,
            imaginary: t,
        })
    } else {
        Ok(Complex {
            real: b.negate().divide(&twice, precision, run)?,
            imaginary: t.negate(),
        })
    }
}

/// `|w|` as a ball.
fn modulus(a: &Ball, b: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    let norm = square(a, precision, run)?.add(&square(b, precision, run)?, precision)?;
    root(&norm, precision, run)
}

/// Real boxes: `√a` for `a >= 0`, `i √(-a)` for `a <= 0`; a ball with both
/// signs has its roots in `[0, √R]` on both axes (the real axis is
/// continuous for the principal root).
fn real_square_root(a: &Ball, precision: u64, run: &Run) -> Result<Complex> {
    if nonnegative(a)? {
        return Ok(Complex::real(root(a, precision, run)?));
    }
    if nonnegative(&a.negate())? {
        return Ok(Complex {
            real: zero(),
            imaginary: root(&a.negate(), precision, run)?,
        });
    }
    let bound = root_up(&magnitude(a)?, run)?;
    let part = clamp_nonnegative(Ball::new(Dyadic::ZERO, &bound)?)?;
    Ok(Complex {
        real: part.clone(),
        imaginary: part,
    })
}

/// A box containing the origin and lying in the closed upper half-plane
/// (`upper`) or the closed right half-plane: `|√w| <= |w|^(1/2)`, `Re √w
/// >= 0`, and `Im √w >= 0` in the upper half-plane.
fn near_origin(w: &Complex, upper: bool, run: &Run) -> Result<Complex> {
    let a = magnitude(&w.real)?;
    let b = magnitude(&w.imaginary)?;
    let norm = a.multiply(&a, run)?.add(&b.multiply(&b, run)?)?;
    let bound = root_up(&root_up(&norm, run)?, run)?;
    let full = Ball::new(Dyadic::ZERO, &bound)?;
    let real = clamp_nonnegative(full.clone())?;
    let imaginary = if upper { real.clone() } else { full };
    Ok(Complex { real, imaginary })
}

/// `√x`, rounded up.
fn root_up(x: &Dyadic, run: &Run) -> Result<Dyadic> {
    Ok(
        x.square_root_rounded(30, Rounding::TowardPositiveInfinity, run)?
            .0,
    )
}
