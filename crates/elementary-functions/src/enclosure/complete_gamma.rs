//! Certified shifted Euler–Maclaurin enclosures on the complete gamma domains.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    balls::{exact, scale, top},
    complex::{self, Complex},
    constants::pi_ball,
    euler_maclaurin::even_coefficients,
    gamma::{add, negate, power, quotient, real, scaled, small_integer, widened},
    integrals::{integer, product, slit_log, undefined},
    intervals::{check, is_real, lower, upper},
    unary,
};

pub(crate) fn gamma_function(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, gamma_box)
}

pub(super) fn gamma_box(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    evaluate(z, bits, Mode::Gamma, run)
}

pub(crate) fn log_gamma(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| evaluate(z, bits, Mode::Log, run))
}

pub(crate) fn polygamma(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    super::gamma::binary(ctx, args, |x, order, bits, run| {
        let Some(n @ 0..=64) = small_integer(order) else {
            return Err(ArithmeticError::NotDetermined.into());
        };
        evaluate(x, bits, Mode::Polygamma(n), run)
    })
}

#[derive(Clone, Copy)]
enum Mode {
    Gamma,
    Log,
    Polygamma(i64),
}

fn factorial(n: i64, bits: u64, run: &Run) -> Result<Ball, Error> {
    let mut value = exact(Dyadic::ONE);
    for j in 2..=n {
        value = value.multiply(&exact(integer(j)), bits, run)?;
    }
    Ok(value)
}

fn evaluate(z: &Complex, bits: u64, mode: Mode, run: &Run) -> Result<Complex, Error> {
    check(&z.real)?;
    check(&z.imaginary)?;
    if is_real(z)
        && z.real.is_exact()
        && z.real.midpoint().signum() <= 0
        && z.real.midpoint().exponent() >= 0
    {
        return Err(undefined(
            "gamma has a pole at nonpositive integer arguments",
        ));
    }
    if matches!(mode, Mode::Log) {
        // Verify the whole input before any recurrence across the cut.
        slit_log(z, bits.min(256) + 16, run)?;
    }
    if let Some(n @ 1..=128) = small_integer(z) {
        if matches!(mode, Mode::Gamma) {
            return Ok(Complex::real(factorial(n - 1, bits + 24, run)?));
        }
        if matches!(mode, Mode::Log) && n <= 2 {
            return Ok(real(0));
        }
    }
    if bits > 512 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    if matches!(mode, Mode::Gamma) && upper(&z.real)? <= integer(-64) {
        // Reflection sends the whole box into the right half-plane. A
        // quotient is returned only if the denominator excludes zero.
        let w = bits + 40;
        let pi = Complex::real(pi_ball(w, run)?);
        let reflected = add(&real(1), &negate(z), w)?;
        let (sine, _) = complex::sine_and_cosine(&product(&pi, z, w, run)?, w, run)?;
        let gamma = evaluate(&reflected, bits, Mode::Gamma, run)?;
        return quotient(&pi, &product(&sine, &gamma, w, run)?, w, run);
    }
    let degree = (bits + 40).div_ceil(5) as i64;
    let r = match mode {
        Mode::Polygamma(n) => n + 1,
        _ => 0,
    };
    let threshold = integer(2 * degree + r + 1);
    let w = bits + 52;
    let mut shift = 0;
    let mut x = z.clone();
    while lower(&x.real)? < threshold {
        run.check()?;
        shift += 1;
        if shift > 1024 {
            return Err(ArithmeticError::NotDetermined.into());
        }
        x = add(z, &real(shift), w)?;
    }
    let target = 2 - 5 * degree;
    let left = lower(&x.real)?;
    let (degree, remainder) = (1..degree)
        .map(|p| (p, remainder_exponent(p, r, &left)))
        .find(|&(_, error)| error <= target)
        .unwrap_or((degree, target));
    let sum = stirling(&x, degree, r, w, remainder, run)?;
    match mode {
        Mode::Gamma => {
            let mut denominator = real(1);
            for j in 0..shift {
                run.check()?;
                denominator = product(&denominator, &add(z, &real(j), w)?, w, run)?;
            }
            quotient(&complex::exp(&sum, w, run)?, &denominator, w, run)
        }
        Mode::Log => {
            let mut sum = sum;
            for j in 0..shift {
                run.check()?;
                sum = add(&sum, &negate(&slit_log(&add(z, &real(j), w)?, w, run)?), w)?;
            }
            Ok(sum)
        }
        Mode::Polygamma(n) => {
            // Differentiate ψ(z+1) = ψ(z) + 1/z, including along the
            // negative real ray between successive poles.
            let magnitude = factorial(n, w, run)?;
            let coefficient = if n % 2 == 0 {
                magnitude.negate()
            } else {
                magnitude
            };
            let mut sum = sum;
            for j in 0..shift {
                run.check()?;
                let base = add(z, &real(j), w)?;
                let inv = quotient(&real(1), &base, w, run)?;
                let term = scaled(&power(&inv, &real(n + 1), w, run)?, &coefficient, w, run)?;
                sum = add(&sum, &term, w)?;
            }
            Ok(sum)
        }
    }
}

/// The differentiated periodic Bernoulli remainder has modulus at most
/// `4 j! / (6^(2p) Re(x)^(j+1))`, with `j = 2p + r - 2`. When a
/// dyadic lower bound on Re(x) dominates every factorial factor, use
/// it to reduce the number of terms, without weakening the error bound.
fn remainder_exponent(p: i64, r: i64, left: &Dyadic) -> i64 {
    let j = 2 * p + r - 2;
    let m = (top(left) - 1).min(1024);
    let factor_bits = i64::from((j as u64).max(1).next_power_of_two().ilog2());
    if m >= factor_bits {
        2 - 5 * p - m - j * (m - factor_bits)
    } else {
        // The shift ensures Re(x) is larger than each factorial factor.
        2 - 5 * p
    }
}

fn stirling(
    x: &Complex,
    degree: i64,
    r: i64,
    w: u64,
    remainder: i64,
    run: &Run,
) -> Result<Complex, Error> {
    let half = scale(&exact(Dyadic::ONE), -1)?;
    let inv = quotient(&real(1), x, w, run)?;
    let inv_squared = product(&inv, &inv, w, run)?;
    let log = || slit_log(x, w, run);
    let mut sum = match r {
        0 => {
            let twice_pi = Complex::real(scale(&pi_ball(w, run)?, 1)?);
            let constant = scaled(&slit_log(&twice_pi, w, run)?, &half, w, run)?;
            let shifted = add(x, &Complex::real(half.negate()), w)?;
            add(
                &add(&product(&shifted, &log()?, w, run)?, &negate(x), w)?,
                &constant,
                w,
            )?
        }
        1 => add(&log()?, &scaled(&inv, &half.negate(), w, run)?, w)?,
        _ => {
            let leading = power(&inv, &real(r - 1), w, run)?;
            let correction = product(&leading, &inv, w, run)?;
            let a = scaled(&leading, &factorial(r - 2, w, run)?, w, run)?;
            let b = scaled(&correction, &scale(&factorial(r - 1, w, run)?, -1)?, w, run)?;
            let positive = add(&a, &b, w)?;
            if r % 2 == 0 {
                positive
            } else {
                negate(&positive)
            }
        }
    };
    let factorial = factorial(r, w, run)?;
    let signed = if r % 2 == 0 {
        factorial
    } else {
        factorial.negate()
    };
    let mut derivative = scaled(&power(&inv, &real(r + 1), w, run)?, &signed, w, run)?;
    for (k, coefficient) in even_coefficients(degree as usize, w, run)?
        .iter()
        .enumerate()
        .skip(1)
    {
        run.check()?;
        sum = add(&sum, &scaled(&derivative, coefficient, w, run)?, w)?;
        let j = 2 * k as i64 + r;
        derivative = scaled(
            &product(&derivative, &inv_squared, w, run)?,
            &exact(integer(j * (j - 1))),
            w,
            run,
        )?;
    }
    // The periodic Bernoulli remainder is real on the real axis.
    widened(sum, &Dyadic::power_of_two(remainder), is_real(x))
}
