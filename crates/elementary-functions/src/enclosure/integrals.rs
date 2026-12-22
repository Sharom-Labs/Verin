//! Ball evaluation of the exponential and logarithmic integrals.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, ErrorKind, Value};

use super::{
    balls::{exact, widen, zero},
    complex::{self, Complex},
    intervals::{check, is_real, is_zero, magnitude, negative, positive},
    logarithm::logarithm,
    unary,
};

pub(crate) fn exponential_integral(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, ei)
}

pub(crate) fn logarithmic_integral(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, li)
}

fn integer(n: i64) -> Dyadic {
    Dyadic::from_integer(&Integer::from_i64(n))
}

fn norm(z: &Complex) -> Result<Dyadic, Error> {
    Ok(magnitude(&z.real)?.add(&magnitude(&z.imaginary)?)?)
}

fn product(a: &Complex, b: &Complex, w: u64, run: &Run) -> Result<Complex, Error> {
    let mul = |x: &Ball, y: &Ball| x.multiply(y, w, run);
    Ok(Complex {
        real: mul(&a.real, &b.real)?.subtract(&mul(&a.imaginary, &b.imaginary)?, w)?,
        imaginary: mul(&a.real, &b.imaginary)?.add(&mul(&a.imaginary, &b.real)?, w)?,
    })
}

fn divide(z: &Complex, n: i64, w: u64, run: &Run) -> Result<Complex, Error> {
    let n = exact(integer(n));
    Ok(Complex {
        real: z.real.divide(&n, w, run)?,
        imaginary: z.imaginary.divide(&n, w, run)?,
    })
}

/// Sum z^k/(k k!). The stored term is z^k/k!, and once
/// |z|/(k+1) <= 1/2, twice the first omitted term bounds the tail.
fn ei_series(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let size = norm(z)?;
    let Some(bound) = (0..=12).find(|&e| size <= Dyadic::power_of_two(e)) else {
        return Err(ArithmeticError::NotDetermined.into());
    };
    let size_bound = 1_i64 << bound;
    // The sum of magnitudes is at most exp(size_bound) < 4^size_bound.
    let w = bits + 2 * size_bound as u64 + 32;
    let epsilon = Dyadic::power_of_two(-(bits as i64));
    let real = is_real(z);
    let mut term = z.clone();
    let mut sum = Complex::real(zero());
    for k in 1..=(4 * size_bound + 2 * bits as i64 + 32) {
        run.check()?;
        let piece = divide(&term, k, w, run)?;
        if size <= integer(k).multiply_by_power_of_two(-1)? {
            let tail = norm(&piece)?.multiply_by_power_of_two(1)?;
            if tail <= epsilon {
                return Ok(Complex {
                    real: widen(sum.real, &tail)?,
                    imaginary: if real {
                        zero()
                    } else {
                        widen(sum.imaginary, &tail)?
                    },
                });
            }
        }
        sum.real = sum.real.add(&piece.real, w)?;
        sum.imaginary = sum.imaginary.add(&piece.imaginary, w)?;
        term = divide(&product(&term, z, w, run)?, k + 1, w, run)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}

/// For T > 0, Ei(-T) = -∫_T^∞ exp(-t)/t dt, so
/// |gamma + log(T) + series(-T)| <= exp(-T)/T < 2^-T for T >= 1.
fn euler_mascheroni(bits: u64, run: &Run) -> Result<Ball, Error> {
    let t = exact(integer(bits as i64));
    let sum = ei_series(&Complex::real(t.negate()), bits, run)?.real;
    let log = logarithm(&t, bits, run)?;
    Ok(widen(
        (sum.add(&log, bits)?).negate(),
        &Dyadic::power_of_two(-(bits as i64)),
    )?)
}

/// Admit off-cut boxes and real principal values, never boxes containing
/// points on both the principal-value segment and a complex side.
fn pv_log(z: &Complex, w: u64, run: &Run) -> Result<Complex, Error> {
    if is_real(z) && negative(&z.real)? {
        return Ok(Complex::real(logarithm(&z.real.negate(), w, run)?));
    }
    slit_log(z, w, run)
}

fn slit_log(z: &Complex, w: u64, run: &Run) -> Result<Complex, Error> {
    if positive(&z.real)? || positive(&z.imaginary)? || negative(&z.imaginary)? {
        return complex::log(z, w, run);
    }
    Err(ArithmeticError::NotDetermined.into())
}

fn undefined(message: &str) -> Error {
    Error::new(ErrorKind::Undefined { condition: None }, message)
}

fn ei(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    check(&z.real)?;
    check(&z.imaginary)?;
    if is_real(z) && is_zero(&z.real) {
        return Err(undefined("the exponential integral is singular at zero"));
    }
    let w = bits + 24;
    let log = pv_log(z, w, run)?;
    let sum = ei_series(z, w, run)?;
    let gamma = euler_mascheroni(w, run)?;
    Ok(Complex {
        real: log.real.add(&sum.real, w)?.add(&gamma, w)?,
        imaginary: log.imaginary.add(&sum.imaginary, w)?,
    })
}

fn li(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    check(&z.real)?;
    check(&z.imaginary)?;
    if is_real(z) && super::intervals::is_exactly(&z.real, 1) {
        return Err(undefined("the logarithmic integral is singular at one"));
    }
    ei(&slit_log(z, bits + 24, run)?, bits, run)
}
