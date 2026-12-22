//! Hankel and spherical Bessel functions from their cylindrical normalizations.

use verin_arithmetic::ArithmeticError;
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    bessel::{Family, outgoing_tail, value},
    complex::{Complex, sine_and_cosine},
    constants::pi_ball,
    gamma::{add, binary, negate, power, quotient, real, small_integer},
    hypergeometric::pfq,
    integrals::{product, undefined},
};

fn hankel(x: &Complex, nu: &Complex, bits: u64, run: &Run, second: bool) -> Result<Complex, Error> {
    if bits <= 448
        && (!second || super::intervals::is_real(x))
        && let Some(mut hankel) = outgoing_tail(x, nu, bits + 48, run)?
    {
        if second {
            hankel.imaginary = hankel.imaginary.negate();
        }
        return Ok(hankel);
    }
    let y = value(Family::Y, x, nu, bits, run)?;
    let iy = Complex {
        real: y.imaginary.negate(),
        imaginary: y.real,
    };
    let j = value(Family::J, x, nu, bits, run)?;
    add(&j, &if second { negate(&iy) } else { iy }, bits + 32)
}

fn integer_j(x: &Complex, n: i64, w: u64, run: &Run) -> Result<Complex, Error> {
    let half = quotient(&real(1), &real(2), w, run)?;
    let x2 = product(x, x, w, run)?;
    let z = quotient(&negate(&x2), &real(4), w, run)?;
    let a = add(&real(n + 1), &half, w)?;
    let mut leading = power(x, &real(n), w, run)?;
    for k in 1..=n {
        run.check()?;
        leading = quotient(&leading, &real(2 * k + 1), w, run)?;
    }
    product(&leading, &pfq(&z, &[], &[a], w, run)?, w, run)
}

fn integer_y(x: &Complex, n: i64, w: u64, run: &Run) -> Result<Complex, Error> {
    if small_integer(x) == Some(0) {
        return Err(undefined(
            "the spherical Bessel function of the second kind has a pole at zero",
        ));
    }
    let (sin, cos) = sine_and_cosine(x, w, run)?;
    let mut previous = quotient(&negate(&cos), x, w, run)?;
    if n == 0 {
        return Ok(previous);
    }
    let mut current = quotient(&add(&previous, &negate(&sin), w)?, x, w, run)?;
    for k in 1..n {
        run.check()?;
        let leading = quotient(&product(&real(2 * k + 1), &current, w, run)?, x, w, run)?;
        let next = add(&leading, &negate(&previous), w)?;
        previous = current;
        current = next;
    }
    Ok(current)
}

fn spherical(
    x: &Complex,
    nu: &Complex,
    bits: u64,
    run: &Run,
    second: bool,
) -> Result<Complex, Error> {
    if bits > 416 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let w = bits + 32;
    if let Some(n) = small_integer(nu).filter(|n| (0..=64).contains(n)) {
        return if second {
            integer_y(x, n, w, run)
        } else {
            integer_j(x, n, w, run)
        };
    }
    let half = quotient(&real(1), &real(2), w, run)?;
    let nu = add(nu, &half, w)?;
    let radius = quotient(
        &Complex::real(pi_ball(w, run)?),
        &product(&real(2), x, w, run)?,
        w,
        run,
    )?;
    let scale = power(&radius, &half, w, run)?;
    let f = value(if second { Family::Y } else { Family::J }, x, &nu, w, run)?;
    product(&scale, &f, w, run)
}

pub(crate) fn hankel_first_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| {
        hankel(x, nu, bits, run, false)
    })
}

pub(crate) fn hankel_second_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| hankel(x, nu, bits, run, true))
}

pub(crate) fn spherical_bessel_first_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| {
        spherical(x, nu, bits, run, false)
    })
}

pub(crate) fn spherical_bessel_second_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| {
        spherical(x, nu, bits, run, true)
    })
}
