//! `artanh` and `arctan` (principal branches): `artanh z = (log(1 + z) -
//! log(1 - z)) / 2`, undefined at `±1`, cuts `(-∞, -1]` from above and `[1,
//! ∞)` from below; `arctan z = -i artanh(iz)`, undefined at `±i`.
//!
//! Real `artanh`: `log1p(t) / 2` with `t = 2x/(1 - x)` inside `(-1, 1)`,
//! and outside `Re = log1p(2/(x - 1)) / 2`, `Im = ∓π/2`; `log1p(t)` is the
//! logarithm of `1 + t` formed with enough extra bits to keep `t` relative,
//! so small results stay relatively accurate. The radius enters through
//! `|artanh'| = 1/|1 - x²|` at the point nearest `±1` (or the values at both
//! ends for a ball near `±1`). Real `arctan`: [`inverse_tangent`] at the
//! midpoint, widened by `r / (1 + L²)`, `L` the smallest `|x|`.
//!
//! Complex `artanh`: `Re = log1p(4x / ((1 - x)² + y²)) / 4` and
//! `Im = (arg(1 + z) - arg(1 - z)) / 2`, with `Im(1 ± z) = ±y` exactly, so
//! the box decides the side of each logarithm's cut exactly.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic};
use verin_execution::Run;
use verin_kernel::Error;

use super::balls::{GUARD, exact, one, relative_bits, scale};
use super::complex::Complex;
use super::constants::pi_ball;
use super::intervals::log_positive as logarithm;
use super::intervals::{
    Result, hull, is_exactly, is_real, is_zero, lower, magnitude, product_down, settle,
    spread_over, square, sum_down, times_i, times_minus_i, undefined, upper,
};
use super::inverse_tangent::inverse_tangent;
use super::near_zero::odd_near_zero;
use super::point_angle::point_angle;

pub(crate) fn artanh(
    z: &Complex,
    precision: u64,
    run: &Run,
) -> std::result::Result<Complex, Error> {
    if is_real(z) && (is_exactly(&z.real, 1) || is_exactly(&z.real, -1)) {
        return Err(undefined("artanh is undefined at 1 and -1"));
    }
    if is_real(z) {
        return Ok(real_artanh(&z.real, precision, run)?);
    }
    settle(complex_artanh(z, precision, run).map_err(Error::from))
}

pub(crate) fn arctan(
    z: &Complex,
    precision: u64,
    run: &Run,
) -> std::result::Result<Complex, Error> {
    if is_real(z) {
        return Ok(Complex::real(arctan_real(&z.real, precision, run)?));
    }
    if is_zero(&z.real) && (is_exactly(&z.imaginary, 1) || is_exactly(&z.imaginary, -1)) {
        return Err(undefined("arctan is undefined at i and -i"));
    }
    Ok(times_minus_i(&artanh(&times_i(z), precision, run)?))
}

/// `arctan` over a real ball.
pub(crate) fn arctan_real(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    let m = x.midpoint();
    let r = x.radius();
    let center = inverse_tangent(&exact(m.clone()), precision + GUARD, run)?;
    if r.is_zero() {
        return Ok(center);
    }
    let smallest = m.abs().subtract(r)?;
    let smallest = if smallest.is_negative() {
        Dyadic::ZERO
    } else {
        smallest
    };
    let square = product_down(&smallest, &smallest, run)?;
    spread_over(center, r, &sum_down(&square, &Dyadic::ONE)?, run)
}

/// `log(1 + t)` for `t > -1`, relatively accurate for small `t`.
fn logarithm_of_one_plus(t: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    super::intervals::check(t)?;
    let bits = precision + relative_bits(t.midpoint(), precision);
    logarithm(&one().add(t, bits)?, precision, run)
}

/// `artanh` over a real ball other than `±1` exactly.
fn real_artanh(x: &Ball, precision: u64, run: &Run) -> Result<Complex> {
    let low = lower(x)?;
    let high = upper(x)?;
    let minus_one = Dyadic::ONE.negate();
    if low > minus_one && high < Dyadic::ONE {
        if let Some(value) = odd_near_zero(x, precision, run)? {
            return Ok(Complex::real(value));
        }
        return Ok(Complex::real(real_part(x, true, precision, run)?));
    }
    let working = precision + GUARD;
    let half_pi = scale(&pi_ball(working, run)?, -1)?;
    if low > Dyadic::ONE {
        return Ok(Complex {
            real: real_part(x, false, precision, run)?,
            imaginary: half_pi.negate(),
        });
    }
    if high < minus_one {
        return Ok(Complex {
            real: real_part(x, false, precision, run)?,
            imaginary: half_pi,
        });
    }
    // The ball reaches a pole.
    Err(ArithmeticError::NotDetermined)
}

/// `(1/2) log |(1 + x)/(1 - x)|` over a real ball inside (`inside`) or
/// outside `[-1, 1]`, away from `±1`: increasing inside, decreasing on each
/// side outside, with `|f'| = 1/|1 - x²|`.
fn real_part(x: &Ball, inside: bool, precision: u64, run: &Run) -> Result<Ball> {
    let m = x.midpoint();
    let r = x.radius();
    if r.is_zero() {
        return real_part_point(m, precision, run);
    }
    // The point nearest ±1: |x| = M inside, L = |m| - r outside.
    let near = if inside {
        magnitude(x)?
    } else {
        m.abs().subtract(r)?
    };
    let gap = if inside {
        Dyadic::ONE.subtract(&near)?
    } else {
        near.subtract(&Dyadic::ONE)?
    };
    if gap >= r.multiply_by_power_of_two(2)? {
        let product = product_down(&gap, &near.add(&Dyadic::ONE)?, run)?;
        let center = real_part_point(m, precision, run)?;
        return spread_over(center, r, &product, run);
    }
    let bottom = real_part_point(&lower(x)?, precision, run)?;
    let top = real_part_point(&upper(x)?, precision, run)?;
    if inside {
        hull(&bottom, &top)
    } else {
        hull(&top, &bottom)
    }
}

/// `(1/2) log |(1 + m)/(1 - m)|` for `|m| != 1`: `log1p(2m/(1 - m))/2`
/// inside, `log1p(2/(m - 1))/2` outside.
fn real_part_point(m: &Dyadic, precision: u64, run: &Run) -> Result<Ball> {
    let working = precision + GUARD + relative_bits(m, precision);
    let x = exact(m.clone());
    let two = exact(Dyadic::power_of_two(1));
    let t = if m.abs() < Dyadic::ONE {
        scale(&x, 1)?.divide(&one().subtract(&x, working)?, working, run)?
    } else {
        two.divide(&x.subtract(&one(), working)?, working, run)?
    };
    scale(&logarithm_of_one_plus(&t, working, run)?, -1)
}

fn complex_artanh(z: &Complex, precision: u64, run: &Run) -> Result<Complex> {
    let working = precision + GUARD;
    let (x, y) = (&z.real, &z.imaginary);
    let below = one().subtract(x, working)?;
    let above = one().add(x, working)?;
    let denominator = square(&below, working, run)?.add(&square(y, working, run)?, working)?;
    let t = scale(x, 2)?.divide(&denominator, working, run)?;
    let real = scale(&logarithm_of_one_plus(&t, working, run)?, -2)?;
    let plus = point_angle(y, &above, working, run)?;
    let minus = point_angle(&y.negate(), &below, working, run)?;
    Ok(Complex {
        real,
        imaginary: scale(&plus.subtract(&minus, working)?, -1)?,
    })
}
