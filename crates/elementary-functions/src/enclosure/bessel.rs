//! Certified cylindrical Bessel functions on the principal sheet.

use verin_arithmetic::{ArithmeticError, Dyadic};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    balls::scale,
    complete_gamma::gamma_box,
    complex::{Complex, sine_and_cosine},
    constants::pi_ball,
    gamma::{add, binary, negate, power, quotient, real, scaled, small_integer, widened},
    hypergeometric::pfq,
    integrals::{euler_mascheroni, norm, product, slit_log, undefined},
    intervals::{is_real, lower},
};

#[derive(Clone, Copy)]
pub(super) enum Family {
    J,
    I,
    Y,
    K,
}

fn indeterminate() -> Error {
    ArithmeticError::NotDetermined.into()
}

fn half(x: &Complex) -> Result<Complex, Error> {
    Ok(Complex {
        real: scale(&x.real, -1)?,
        imaginary: scale(&x.imaginary, -1)?,
    })
}

fn first(x: &Complex, nu: &Complex, modified: bool, w: u64, run: &Run) -> Result<Complex, Error> {
    let mut negative = false;
    let nu = if let Some(n) = small_integer(nu) {
        if n < 0 {
            negative = !modified && n % 2 != 0;
            real(-n)
        } else {
            nu.clone()
        }
    } else {
        if is_real(nu) && nu.real.is_exact() && nu.real.midpoint().exponent() >= 0 {
            // A large integer outside the working limit is still not a gamma pole.
            return Err(indeterminate());
        }
        nu.clone()
    };
    if small_integer(x) == Some(0) {
        if small_integer(&nu) == Some(0) {
            return Ok(real(1));
        }
        if lower(&nu.real)? > Dyadic::ZERO {
            return Ok(real(0));
        }
        return Err(indeterminate());
    }
    let x = half(x)?;
    let mut z = product(&x, &x, w, run)?;
    if !modified {
        z = negate(&z);
    }
    let a = add(&nu, &real(1), w)?;
    let series = pfq(&z, &[], std::slice::from_ref(&a), w, run)?;
    let numerator = product(&power(&x, &nu, w, run)?, &series, w, run)?;
    let value = quotient(&numerator, &gamma_box(&a, w, run)?, w, run)?;
    Ok(if negative { negate(&value) } else { value })
}

/// Return the harmonic-weighted order-zero series S and x*S' with a
/// geometric tail once the adjacent ratios of both streams are below 1/2.
fn harmonic_series(
    x: &Complex,
    modified: bool,
    w: u64,
    run: &Run,
) -> Result<(Complex, Complex), Error> {
    let half_x = half(x)?;
    let mut z = product(&half_x, &half_x, w, run)?;
    if !modified {
        z = negate(&z);
    }
    let size = norm(&z)?;
    let real_output = is_real(x);
    let target = Dyadic::power_of_two(-(w as i64) + 6);
    let eight_times_size = size.multiply_by_power_of_two(3)?;
    let mut h = real(0);
    let mut term = real(1);
    let (mut s, mut t) = (real(0), real(0));
    for k in 1..=512_i64 {
        run.check()?;
        h = add(&h, &quotient(&real(1), &real(k), w, run)?, w)?;
        term = quotient(&product(&term, &z, w, run)?, &real(k * k), w, run)?;
        let delta_s = product(&term, &h, w, run)?;
        let delta_t = product(&delta_s, &real(2 * k), w, run)?;
        s = add(&s, &delta_s, w)?;
        t = add(&t, &delta_t, w)?;
        let next_square = super::integrals::integer((k + 1) * (k + 1));
        if next_square >= eight_times_size {
            let es = norm(&delta_s)?;
            let et = norm(&delta_t)?;
            if es <= target && et <= target {
                return Ok((widened(s, &es, real_output)?, widened(t, &et, real_output)?));
            }
        }
    }
    Err(indeterminate())
}

fn second_integer(
    x: &Complex,
    n: i64,
    modified: bool,
    w: u64,
    run: &Run,
) -> Result<Complex, Error> {
    if n.unsigned_abs() > 64 {
        return Err(indeterminate());
    }
    let l = add(
        &slit_log(&half(x)?, w, run)?,
        &Complex::real(euler_mascheroni(w, run)?),
        w,
    )?;
    let (s, t) = harmonic_series(x, modified, w, run)?;
    let f0 = first(x, &real(0), modified, w, run)?;
    let l_times_f0 = product(&l, &f0, w, run)?;
    let mut previous = if modified {
        add(&s, &negate(&l_times_f0), w)?
    } else {
        add(&l_times_f0, &negate(&s), w)?
    };
    let normalizer = if modified {
        real(1)
    } else {
        quotient(&real(2), &Complex::real(pi_ball(w, run)?), w, run)?
    };
    if n == 0 {
        return product(&normalizer, &previous, w, run);
    }
    let f1 = first(x, &real(1), modified, w, run)?;
    let l_times_f1 = product(&l, &f1, w, run)?;
    let mut current = add(
        &l_times_f1,
        &quotient(
            &if modified {
                add(&f0, &negate(&t), w)?
            } else {
                add(&t, &negate(&f0), w)?
            },
            x,
            w,
            run,
        )?,
        w,
    )?;
    for k in 1..n.abs() {
        run.check()?;
        let recursive = product(&quotient(&real(2 * k), x, w, run)?, &current, w, run)?;
        let next = if modified {
            add(&recursive, &previous, w)?
        } else {
            add(&recursive, &negate(&previous), w)?
        };
        previous = current;
        current = next;
    }
    if !modified && n < 0 && n % 2 != 0 {
        current = negate(&current);
    }
    product(&normalizer, &current, w, run)
}

fn second(x: &Complex, nu: &Complex, modified: bool, w: u64, run: &Run) -> Result<Complex, Error> {
    if small_integer(x) == Some(0) {
        if is_real(nu) {
            return Err(undefined(
                "the origin is excluded from the principal second-kind Bessel function",
            ));
        }
        return Err(indeterminate());
    }
    if let Some(n) = small_integer(nu) {
        return second_integer(x, n, modified, w, run);
    }
    // Verify the sheet even when an uncertain order box happens to
    // contain an integer or a connection numerator is small.
    slit_log(x, w, run)?;
    let pi = pi_ball(w, run)?;
    let (sn, cs) = sine_and_cosine(&scaled(nu, &pi, w, run)?, w, run)?;
    let positive = first(x, nu, modified, w, run)?;
    let negative = first(x, &negate(nu), modified, w, run)?;
    if modified {
        let numerator = add(&negative, &negate(&positive), w)?;
        let twice_sin = add(&sn, &sn, w)?;
        quotient(&scaled(&numerator, &pi, w, run)?, &twice_sin, w, run)
    } else {
        quotient(
            &add(&product(&cs, &positive, w, run)?, &negate(&negative), w)?,
            &sn,
            w,
            run,
        )
    }
}

pub(super) fn value(
    family: Family,
    x: &Complex,
    nu: &Complex,
    bits: u64,
    run: &Run,
) -> Result<Complex, Error> {
    if bits > 448 {
        return Err(indeterminate());
    }
    let w = bits + 48;
    match family {
        Family::J => first(x, nu, false, w, run),
        Family::I => first(x, nu, true, w, run),
        Family::Y => second(x, nu, false, w, run),
        Family::K => second(x, nu, true, w, run),
    }
}

pub(crate) fn bessel_first_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| {
        value(Family::J, x, nu, bits, run)
    })
}

pub(crate) fn bessel_second_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| {
        value(Family::Y, x, nu, bits, run)
    })
}

pub(crate) fn modified_bessel_first_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| {
        value(Family::I, x, nu, bits, run)
    })
}

pub(crate) fn modified_bessel_second_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| {
        value(Family::K, x, nu, bits, run)
    })
}
