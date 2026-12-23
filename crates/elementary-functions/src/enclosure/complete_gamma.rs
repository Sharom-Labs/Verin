//! Certified shifted Euler–Maclaurin enclosures on the complete gamma domains.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, ErrorKind, Value};

use super::{
    balls::{exact, scale, top},
    complex::{self, Complex},
    constants::pi_ball,
    euler_maclaurin::even_coefficients,
    gamma::{add, negate, power, quotient, real, scaled, small_integer, widened},
    integrals::{euler_mascheroni, integer, product, slit_log, undefined},
    intervals::{check, is_real, lower, upper},
    unary,
};

pub(crate) fn gamma_function(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| match gamma_box(z, bits, run) {
        Err(error) if matches!(error.kind, ErrorKind::PrecisionNotReached) => {
            super::gamma::complete_integral(z, bits, run)
        }
        result => result,
    })
}

pub(super) fn gamma_box(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    evaluate(z, bits, Mode::Gamma, run)
}

pub(super) fn digamma_box(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    evaluate(z, bits, Mode::Polygamma(0), run)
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
        if matches!(mode, Mode::Polygamma(0)) && n <= 16 && bits <= 128 {
            // ψ(1) = −γ and ψ(j+1) − ψ(j) = 1/j.
            let w = bits + 12;
            let one = exact(Dyadic::ONE);
            let mut psi = euler_mascheroni(w, run)?.negate();
            for j in 1..n {
                psi = psi.add(&one.divide(&exact(integer(j)), w, run)?, w)?;
            }
            return Ok(Complex::real(psi));
        }
    }
    if bits > 512 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    if upper(&z.real)? <= integer(-64) {
        return if matches!(mode, Mode::Log) {
            log_reflection(z, bits, run)
        } else {
            reflection(z, bits, mode, run)
        };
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

/// Reflection sends the whole box into the right half-plane. It does not
/// assign values when the denominator can contain zero. For polygamma of
/// order n, differentiate the digamma reflection identity n times.
fn reflection(z: &Complex, bits: u64, mode: Mode, run: &Run) -> Result<Complex, Error> {
    let w = bits + 40;
    let pi = Complex::real(pi_ball(w, run)?);
    let reflected = add(&real(1), &negate(z), w)?;
    let (sine, cosine) = complex::sine_and_cosine(&product(&pi, z, w, run)?, w, run)?;
    let value = evaluate(&reflected, bits, mode, run)?;
    let Mode::Polygamma(n) = mode else {
        return quotient(&pi, &product(&sine, &value, w, run)?, w, run);
    };
    let cotangent = quotient(&cosine, &sine, w, run)?;
    let derivative = cotangent_polynomial(&cotangent, n, w, run)?;
    let scaled = product(&power(&pi, &real(n + 1), w, run)?, &derivative, w, run)?;
    let signed = if n % 2 == 0 { value } else { negate(&value) };
    add(&signed, &negate(&scaled), w)
}

/// Reflect analytic log gamma without replacing its unwrapped imaginary
/// part by a principal argument. In the upper half-plane,
/// sin(πz) = (i/2) exp(-iπz) (1-exp(2iπz)); the last factor has positive
/// real part. This logarithm of sine matches the real log on 0<z<1,
/// fixing the additive multiple of 2πi in the reflection identity.
fn log_reflection(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let conjugate = |z: &Complex| Complex {
        real: z.real.clone(),
        imaginary: z.imaginary.negate(),
    };
    let below = upper(&z.imaginary)?.signum() < 0;
    let above;
    let z = if below {
        above = conjugate(z);
        &above
    } else if lower(&z.imaginary)?.signum() > 0 {
        z
    } else {
        return Err(ArithmeticError::NotDetermined.into());
    };
    let w = bits + 44;
    let pi = pi_ball(w, run)?;
    let pi_z = scaled(z, &pi, w, run)?;
    let i_pi_z = Complex {
        real: pi_z.imaginary.negate(),
        imaginary: pi_z.real,
    };
    let exponent = scaled(&i_pi_z, &exact(integer(2)), w, run)?;
    let exponential = complex::exp(&exponent, w, run)?;
    let correction = slit_log(&add(&real(1), &negate(&exponential), w)?, w, run)?;
    let constant = Complex {
        real: slit_log(&Complex::real(scale(&pi, 1)?), w, run)?.real,
        imaginary: scale(&pi, -1)?.negate(),
    };
    let reflected = evaluate(&add(&real(1), &negate(z), w)?, bits, Mode::Log, run)?;
    let result = add(&constant, &i_pi_z, w)?;
    let result = add(&result, &negate(&correction), w)?;
    let result = add(&result, &negate(&reflected), w)?;
    Ok(if below { conjugate(&result) } else { result })
}

/// `P_n(cot t)` is the nth derivative of cot(t). The coefficients
/// are exact: P_0(t)=t and P_(n+1)(t)=-(1+t²) P'_n(t).
fn cotangent_polynomial(cot: &Complex, n: i64, w: u64, run: &Run) -> Result<Complex, Error> {
    let mut coefficients = vec![Integer::ZERO, Integer::ONE];
    for _ in 0..n {
        run.check()?;
        let mut next = vec![Integer::ZERO; coefficients.len() + 1];
        for (k, c) in coefficients.iter().enumerate().skip(1) {
            if c.is_zero() {
                continue;
            }
            let term = Integer::from_i64(k as i64).multiply(c, run)?;
            next[k - 1] = next[k - 1].subtract(&term);
            next[k + 1] = next[k + 1].subtract(&term);
        }
        coefficients = next;
    }
    let mut value = real(0);
    for c in coefficients.into_iter().rev() {
        let coefficient = Complex::real(exact(Dyadic::from_integer(&c)));
        value = add(&product(&value, cot, w, run)?, &coefficient, w)?;
    }
    Ok(value)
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
