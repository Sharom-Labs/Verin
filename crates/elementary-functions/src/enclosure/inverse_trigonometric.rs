//! `arcsin` and `arccos` (principal branches; cuts `(-∞, -1)` and `(1, ∞)`,
//! the right cut taking the value from below and the left from above).
//!
//! Real `|x| <= 1`: `arcsin x = atan(x / √(1 - x²))` for `x² <= 1/2`, else
//! `±π/2 - atan(√(1 - x²) / x)`; `arccos x = π/2 - atan(x / √(1 - x²))`
//! for `x² <= 1/2`, else `atan(√(1 - x²)/x)` (plus `π` for `x < 0`), so
//! every `atan` argument is at most one in size and `arccos` stays
//! relatively accurate near `1`; `1 - x²` is `(1 - x)(1 + x)`. Real `|x| >
//! 1`: `arcsin x = ±(π/2 - i arcosh |x|)`, `arccos x = i arcosh x` or `π - i
//! arcosh |x|`. The argument's radius enters through `|f'| = 1/√(1 - x²)`
//! at the end nearest `±1`, or for wide balls near `±1` through the values
//! at both ends (both are monotone).
//!
//! Complex (Kahan): with `s = √(1 - z)` and `t = √(1 + z)`, `arcsin z =
//! atan2(Re z, Re(s t)) + i arsinh(Im(conj(s) t))` and `arccos z = 2
//! atan2(Re s, Re t) + i arsinh(Im(conj(t) s))`. The cuts of both roots are
//! the cuts of the functions, met on the same sides, and `Im(1 ∓ z) = ∓Im z`
//! exactly, so a box decides its side exactly; `Re(s t)`, `Re s`, `Re t` are
//! nonnegative.

use cedar_arithmetic::{Ball, Dyadic};
use cedar_execution::Run;
use cedar_kernel::Error;

use super::balls::{GUARD, exact, hull, one, relative_bits, scale};
use super::complex::Complex;
use super::constants::pi_ball;
use super::intervals::{
    Result, clamp_nonnegative, is_real, lower, magnitude, product_down, root, root_down, settle,
    spread_over, upper,
};
use super::inverse_hyperbolic::{arcosh_real, arsinh_real};
use super::inverse_tangent::inverse_tangent;
use super::near_zero::odd_near_zero;
use super::point_angle::point_angle;
use super::square_root::square_root;

pub(crate) fn arcsin(
    z: &Complex,
    precision: u64,
    run: &Run,
) -> std::result::Result<Complex, Error> {
    if is_real(z) {
        if let Some(value) = real_argument(&z.real, true, precision, run)? {
            return Ok(value);
        }
    }
    settle(complex_arcsin(z, precision, run).map_err(Error::from))
}

pub(crate) fn arccos(
    z: &Complex,
    precision: u64,
    run: &Run,
) -> std::result::Result<Complex, Error> {
    if is_real(z) {
        if let Some(value) = real_argument(&z.real, false, precision, run)? {
            return Ok(value);
        }
    }
    settle(complex_arccos(z, precision, run).map_err(Error::from))
}

/// `arcsin` (`sine`) or `arccos` of a real ball inside `[-1, 1]`, above
/// `1`, or below `-1`; `None` for a ball reaching across `±1`.
fn real_argument(x: &Ball, sine: bool, precision: u64, run: &Run) -> Result<Option<Complex>> {
    let low = lower(x)?;
    let high = upper(x)?;
    let minus_one = Dyadic::ONE.negate();
    if low >= minus_one && high <= Dyadic::ONE {
        let value = if sine {
            arcsin_real(x, precision, run)?
        } else {
            arccos_real(x, precision, run)?
        };
        return Ok(Some(Complex::real(value)));
    }
    let working = precision + GUARD;
    let half_pi = scale(&pi_ball(working, run)?, -1)?;
    if low > Dyadic::ONE {
        let size = arcosh_real(x, precision, run)?;
        return Ok(Some(if sine {
            Complex {
                real: half_pi,
                imaginary: size.negate(),
            }
        } else {
            Complex {
                real: Ball::from_dyadic(Dyadic::ZERO),
                imaginary: size,
            }
        }));
    }
    if high < minus_one {
        let size = arcosh_real(&x.negate(), precision, run)?;
        return Ok(Some(if sine {
            Complex {
                real: half_pi.negate(),
                imaginary: size,
            }
        } else {
            Complex {
                real: pi_ball(working, run)?,
                imaginary: size.negate(),
            }
        }));
    }
    Ok(None)
}

/// `arcsin` over a real ball inside `[-1, 1]`.
pub(crate) fn arcsin_real(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if let Some(value) = odd_near_zero(x, precision, run)? {
        return Ok(value);
    }
    unit_interval(x, true, precision, run)
}

/// `arccos` over a real ball inside `[-1, 1]`.
pub(crate) fn arccos_real(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    unit_interval(x, false, precision, run)
}

/// `arcsin` (`sine`) or `arccos` over a real ball inside `[-1, 1]`: the
/// value at the midpoint widened by `r / √((1 - M)(1 + M))`, `M = |m| + r`,
/// when the ball is at most a quarter of its distance to `±1` wide;
/// otherwise the values at both ends.
fn unit_interval(x: &Ball, sine: bool, precision: u64, run: &Run) -> Result<Ball> {
    let r = x.radius();
    let m = x.midpoint();
    if r.is_zero() {
        return point(m, sine, precision, run);
    }
    let largest = magnitude(x)?;
    let gap = Dyadic::ONE.subtract(&largest)?;
    if gap >= r.multiply_by_power_of_two(2)? {
        let product = product_down(&gap, &Dyadic::ONE.add(&largest)?, run)?;
        let center = point(m, sine, precision, run)?;
        return spread_over(center, r, &root_down(&product, run)?, run);
    }
    let low = point(&lower(x)?, sine, precision, run)?;
    let high = point(&upper(x)?, sine, precision, run)?;
    if sine {
        hull(&low, &high)
    } else {
        hull(&high, &low)
    }
}

fn point(m: &Dyadic, sine: bool, precision: u64, run: &Run) -> Result<Ball> {
    if sine {
        arcsin_point(m, precision, run)
    } else {
        arccos_point(m, precision, run)
    }
}

/// `√(1 - x²)` as `√((1 - x)(1 + x))`.
fn complement(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    let below = one().subtract(x, precision)?;
    let above = one().add(x, precision)?;
    root(&below.multiply(&above, precision, run)?, precision, run)
}

/// `x² <= 1/2`, exactly.
fn small(m: &Dyadic, run: &Run) -> Result<bool> {
    Ok(m.multiply(m, run)?.multiply_by_power_of_two(1)? <= Dyadic::ONE)
}

/// `arcsin m` for `|m| <= 1`.
fn arcsin_point(m: &Dyadic, precision: u64, run: &Run) -> Result<Ball> {
    let working = precision + GUARD + relative_bits(m, precision);
    let x = exact(m.clone());
    let cosine = complement(&x, working, run)?;
    if small(m, run)? {
        return inverse_tangent(&x.divide(&cosine, working, run)?, working, run);
    }
    let angle = inverse_tangent(&cosine.divide(&x, working, run)?, working, run)?;
    let half_pi = scale(&pi_ball(working, run)?, -1)?;
    let side = if m.is_negative() {
        half_pi.negate()
    } else {
        half_pi
    };
    side.subtract(&angle, working)
}

/// `arccos m` for `|m| <= 1`.
fn arccos_point(m: &Dyadic, precision: u64, run: &Run) -> Result<Ball> {
    let working = precision + GUARD;
    let x = exact(m.clone());
    let sine = complement(&x, working, run)?;
    if small(m, run)? {
        let angle = inverse_tangent(&x.divide(&sine, working, run)?, working, run)?;
        return scale(&pi_ball(working, run)?, -1)?.subtract(&angle, working);
    }
    let angle = inverse_tangent(&sine.divide(&x, working, run)?, working, run)?;
    if m.is_negative() {
        return pi_ball(working, run)?.add(&angle, working);
    }
    Ok(angle)
}

/// `(√(1 - z), √(1 + z))`.
fn roots(z: &Complex, precision: u64, run: &Run) -> Result<(Complex, Complex)> {
    let below = Complex {
        real: one().subtract(&z.real, precision)?,
        imaginary: z.imaginary.negate(),
    };
    let above = Complex {
        real: one().add(&z.real, precision)?,
        imaginary: z.imaginary.clone(),
    };
    Ok((
        square_root(&below, precision, run)?,
        square_root(&above, precision, run)?,
    ))
}

/// `p q - r s`.
fn cross(p: &Ball, q: &Ball, r: &Ball, s: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    p.multiply(q, precision, run)?
        .subtract(&r.multiply(s, precision, run)?, precision)
}

fn complex_arcsin(z: &Complex, precision: u64, run: &Run) -> Result<Complex> {
    let working = precision + GUARD;
    let (s, t) = roots(z, working, run)?;
    let product = cross(&s.real, &t.real, &s.imaginary, &t.imaginary, working, run)?;
    let real = point_angle(&z.real, &clamp_nonnegative(product)?, working, run)?;
    let imaginary = cross(&s.real, &t.imaginary, &s.imaginary, &t.real, working, run)?;
    Ok(Complex {
        real,
        imaginary: arsinh_real(&imaginary, working, run)?,
    })
}

fn complex_arccos(z: &Complex, precision: u64, run: &Run) -> Result<Complex> {
    let working = precision + GUARD;
    let (s, t) = roots(z, working, run)?;
    let s_real = clamp_nonnegative(s.real.clone())?;
    let t_real = clamp_nonnegative(t.real.clone())?;
    let real = scale(&point_angle(&s_real, &t_real, working, run)?, 1)?;
    let imaginary = cross(&t.real, &s.imaginary, &t.imaginary, &s.real, working, run)?;
    Ok(Complex {
        real,
        imaginary: arsinh_real(&imaginary, working, run)?,
    })
}
