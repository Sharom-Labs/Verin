//! `arsinh` and `arcosh` (principal branches).
//!
//! Real: `arsinh x = sign(x) log(|x| + √(1 + x²))`, `arcosh x = log(x +
//! √((x - 1)(x + 1)))` for `x >= 1`, with extra working bits where the
//! logarithm's argument is near one (small `|x|`, `x` near `1`), and the
//! odd near-zero bound for tiny `arsinh` arguments. The radius enters
//! through `|arsinh'| <= 1/√(1 + L²)`, `L` the smallest `|x|`, and
//! `arcosh' = 1/√(x² - 1)` at the lower end (or the values at both ends
//! for a ball near `1`). Real `arcosh` below one: `i arccos x` on `[-1,
//! 1]`, `arcosh |x| + iπ` below `-1` (the cut `(-∞, 1)` takes the values
//! from above).
//!
//! Complex: `arsinh z = -i arcsin(iz)`;
//! `arcosh z = arsinh(Re(conj(s) t)) + 2i atan2(Im s, Re t)` with
//! `s = √(z - 1)`, `t = √(z + 1)` (Kahan),
//! whose root cuts are the cut of `arcosh`, met from above, with `Im(z ∓
//! 1) = Im z` exactly.

use cedar_arithmetic::{Ball, Dyadic};
use cedar_execution::Run;
use cedar_kernel::Error;

use super::balls::{GUARD, exact, one, relative_bits, scale, zero};
use super::complex::Complex;
use super::constants::pi_ball;
use super::intervals::log_positive as logarithm;
use super::intervals::{
    Result, clamp_nonnegative, hull, is_real, lower, product_down, root, root_down, settle,
    spread_over, sum_down, times_i, times_minus_i, upper,
};
use super::inverse_trigonometric::{arccos_real, arcsin};
use super::near_zero::odd_near_zero;
use super::point_angle::point_angle;
use super::square_root::square_root;

pub(crate) fn arsinh(
    z: &Complex,
    precision: u64,
    run: &Run,
) -> std::result::Result<Complex, Error> {
    if is_real(z) {
        return Ok(Complex::real(arsinh_real(&z.real, precision, run)?));
    }
    Ok(times_minus_i(&arcsin(&times_i(z), precision, run)?))
}

/// `arsinh` over a real ball.
pub(crate) fn arsinh_real(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    super::intervals::check(x)?;
    if let Some(value) = odd_near_zero(x, precision, run)? {
        return Ok(value);
    }
    let m = x.midpoint();
    let r = x.radius();
    let center = arsinh_point(m, precision, run)?;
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
    let denominator = root_down(&sum_down(&square, &Dyadic::ONE)?, run)?;
    spread_over(center, r, &denominator, run)
}

fn arsinh_point(m: &Dyadic, precision: u64, run: &Run) -> Result<Ball> {
    let working = precision + GUARD + relative_bits(m, precision);
    let size = exact(m.abs());
    let square = size.multiply(&size, working, run)?;
    let hypotenuse = root(&one().add(&square, working)?, working, run)?;
    let value = logarithm(&size.add(&hypotenuse, working)?, working, run)?;
    Ok(if m.is_negative() {
        value.negate()
    } else {
        value
    })
}

pub(crate) fn arcosh(
    z: &Complex,
    precision: u64,
    run: &Run,
) -> std::result::Result<Complex, Error> {
    if is_real(z)
        && let Some(value) = real_argument(&z.real, precision, run)?
    {
        return Ok(value);
    }
    settle(complex_arcosh(z, precision, run).map_err(Error::from))
}

fn real_argument(x: &Ball, precision: u64, run: &Run) -> Result<Option<Complex>> {
    let low = lower(x)?;
    let high = upper(x)?;
    let minus_one = Dyadic::ONE.negate();
    if low >= Dyadic::ONE {
        return Ok(Some(Complex::real(arcosh_real(x, precision, run)?)));
    }
    if low >= minus_one && high <= Dyadic::ONE {
        return Ok(Some(Complex {
            real: zero(),
            imaginary: arccos_real(x, precision, run)?,
        }));
    }
    if high <= minus_one {
        return Ok(Some(Complex {
            real: arcosh_real(&x.negate(), precision, run)?,
            imaginary: pi_ball(precision + GUARD, run)?,
        }));
    }
    Ok(None)
}

/// `arcosh` over a real ball at or above one.
pub(crate) fn arcosh_real(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    let m = x.midpoint();
    let r = x.radius();
    if r.is_zero() {
        return arcosh_point(m, precision, run);
    }
    let low = lower(x)?;
    let gap = low.subtract(&Dyadic::ONE)?;
    if gap >= r.multiply_by_power_of_two(2)? {
        // arcosh' = 1/√((x - 1)(x + 1)), largest at the lower end.
        let product = product_down(&gap, &low.add(&Dyadic::ONE)?, run)?;
        let center = arcosh_point(m, precision, run)?;
        return spread_over(center, r, &root_down(&product, run)?, run);
    }
    let bottom = arcosh_point(&low, precision, run)?;
    let top = arcosh_point(&upper(x)?, precision, run)?;
    hull(&bottom, &top)
}

fn arcosh_point(m: &Dyadic, precision: u64, run: &Run) -> Result<Ball> {
    let excess = m.subtract(&Dyadic::ONE)?;
    let working = precision + GUARD + relative_bits(&excess, precision);
    let x = exact(m.clone());
    let product = exact(excess).multiply(&one().add(&x, working)?, working, run)?;
    let leg = root(&product, working, run)?;
    logarithm(&x.add(&leg, working)?, working, run)
}

fn complex_arcosh(z: &Complex, precision: u64, run: &Run) -> Result<Complex> {
    let working = precision + GUARD;
    let below = Complex {
        real: z.real.subtract(&one(), working)?,
        imaginary: z.imaginary.clone(),
    };
    let above = Complex {
        real: z.real.add(&one(), working)?,
        imaginary: z.imaginary.clone(),
    };
    let s = square_root(&below, working, run)?;
    let t = square_root(&above, working, run)?;
    let product = s
        .real
        .multiply(&t.real, working, run)?
        .add(&s.imaginary.multiply(&t.imaginary, working, run)?, working)?;
    let real = arsinh_real(&clamp_nonnegative(product)?, working, run)?;
    let t_real = clamp_nonnegative(t.real)?;
    let angle = point_angle(&s.imaginary, &t_real, working, run)?;
    Ok(Complex {
        real,
        imaginary: scale(&angle, 1)?,
    })
}
