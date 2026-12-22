//! Certified rectangular enclosures from the entire power series. For
//! T_j = (±1)^j z^(2j+1)/(j! (2j+1)), the ratio in absolute value is
//! at most |z|²/(j+1). Once that is at most 1/2 for the rest of the
//! series, twice the enclosure's first omitted term bounds its tail.
use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    balls::{self, one, widen, zero},
    complex::Complex,
    constants::pi_ball,
    exponential::exponential,
    unary,
};

pub(crate) fn error_function(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| series(z, bits, run, false, false))
}

pub(crate) fn complementary_error_function(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| series(z, bits, run, false, true))
}

pub(crate) fn imaginary_error_function(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    unary(ctx, args, |z, bits, run| series(z, bits, run, true, false))
}

fn integer(n: i64) -> Ball {
    Ball::from_dyadic(Dyadic::from_integer(&Integer::from_i64(n)))
}

fn upper(a: &Ball) -> Result<Dyadic, ArithmeticError> {
    a.midpoint().abs().add(a.radius())
}

fn norm(z: &Complex) -> Result<Dyadic, ArithmeticError> {
    upper(&z.real)?.add(&upper(&z.imaginary)?)
}

fn product(a: &Complex, b: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let mul = |x: &Ball, y: &Ball| x.multiply(y, bits, run);
    Ok(Complex {
        real: mul(&a.real, &b.real)?.subtract(&mul(&a.imaginary, &b.imaginary)?, bits)?,
        imaginary: mul(&a.real, &b.imaginary)?.add(&mul(&a.imaginary, &b.real)?, bits)?,
    })
}

/// Repeated integration by parts of the real Gaussian tail bounds the
/// remainder by the next term in the expansion after factoring out
/// exp(-x²)/(x sqrt(pi)). Use it only when it reaches the target precision.
fn real_tail(x: &Ball, bits: u64, run: &Run) -> Result<Option<Ball>, Error> {
    let lower = x.midpoint().subtract(x.radius())?;
    if lower < Dyadic::power_of_two(2) {
        return Ok(None);
    }
    let w = bits + 32;
    let square = x.multiply(x, w, run)?;
    let denominator = balls::scale(&square, 1)?;
    let epsilon = Dyadic::power_of_two(-((bits + 12) as i64));
    let mut sum = one();
    let mut term = one();
    for j in 0..(2 * bits as i64 + 16) {
        run.check()?;
        let next = term
            .multiply(&integer(2 * j + 1), w, run)?
            .divide(&denominator, w, run)?;
        let tail = upper(&next)?;
        if tail <= epsilon {
            let root_pi = pi_ball(w, run)?.square_root(w, run)?;
            let prefactor = exponential(&square.negate(), w, run)?.divide(
                &x.multiply(&root_pi, w, run)?,
                w,
                run,
            )?;
            return Ok(Some(prefactor.multiply(&widen(sum, &tail)?, w, run)?));
        }
        if tail >= upper(&term)? {
            break;
        }
        sum = if j % 2 == 0 {
            sum.subtract(&next, w)?
        } else {
            sum.add(&next, w)?
        };
        term = next;
    }
    Ok(None)
}

/// Exactly split the sum when a point on either axis has short ratios.
/// Long dyadics and non-point arguments keep the interval recurrence.
fn short_axis_series(
    x: &Ball,
    bits: u64,
    run: &Run,
    positive: bool,
) -> Result<Option<Ball>, Error> {
    use super::{fast_constants, fast_quotient, fixed};

    let point = x.midpoint();
    if bits < 256
        || !x.radius().is_zero()
        || point.is_zero()
        || !(-16..=2).contains(&point.exponent())
        || point.abs() > Dyadic::power_of_two(2)
    {
        return Ok(None);
    }
    // |x| <= 4 and q <= 2^16 imply p <= 2^18.
    let Some(mantissa) = point.mantissa().abs().to_i64() else {
        return Ok(None);
    };
    let p = (mantissa as u64) << point.exponent().max(0);
    let q = 1_u64 << (-point.exponent()).max(0);
    let p2 = (p * p) as i64 * if positive { 1 } else { -1 };
    let q2 = q * q;
    let scale = bits + 64;
    // With |x| <= 2^e the first omitted term is at most
    // 2^(e(2n+1))/n!. From n >= 2·2^(2e), the remaining ratios
    // have magnitude at most 1/2. Bound log2(n!) by a sum of floors.
    let e = balls::top(point).min(2);
    let mut n = 2_u64 << (2 * e).max(0);
    let mut factorial_bits = (1..=n).map(|k| i64::from(k.ilog2())).sum::<i64>();
    while factorial_bits < scale as i64 + e * (2 * n as i64 + 1) + 1 {
        n += 1;
        factorial_bits += i64::from(n.ilog2());
        if n.is_multiple_of(256) {
            run.check()?;
        }
    }
    let odd = 2 * n + 1;
    if q2.checked_mul(n).and_then(|x| x.checked_mul(odd)).is_none()
        || odd > i64::MAX as u64 / p2.unsigned_abs()
    {
        return Ok(None);
    }
    let sum = fast_constants::short_series(
        n,
        scale,
        p,
        q,
        |j| (p2 * (2 * j + 1) as i64, q2 * (j + 1) * (2 * j + 3)),
        run,
    )?;
    // Two cells for the quotient, one for the geometric tail.
    let midpoint = if point.is_negative() {
        sum.negate()
    } else {
        sum
    };
    let value = fixed::to_ball(midpoint, 3, -(scale as i64))?;
    let root_pi = pi_ball(scale, run)?.square_root(scale, run)?;
    Ok(Some(fast_quotient::divide_ball(
        &balls::scale(&value, 1)?,
        &root_pi,
        scale,
        run,
    )?))
}

pub(super) fn series(
    z: &Complex,
    bits: u64,
    run: &Run,
    positive: bool,
    complement: bool,
) -> Result<Complex, Error> {
    if !positive && upper(&z.imaginary)?.is_zero() {
        let negative = z.real.midpoint().is_negative();
        let real = if negative {
            z.real.negate()
        } else {
            z.real.clone()
        };
        if let Some(tail) = real_tail(&real, bits, run)? {
            let result = match (complement, negative) {
                (true, false) => tail,
                (true, true) => integer(2).subtract(&tail, bits + 32)?,
                (false, false) => one().subtract(&tail, bits + 32)?,
                (false, true) => tail.subtract(&one(), bits + 32)?,
            };
            return Ok(Complex::real(result));
        }
    }
    let axis = if z.imaginary.midpoint().is_zero() && z.imaginary.radius().is_zero() {
        short_axis_series(&z.real, bits, run, positive)?.map(Complex::real)
    } else if z.real.midpoint().is_zero() && z.real.radius().is_zero() {
        short_axis_series(&z.imaginary, bits, run, !positive)?.map(|imaginary| Complex {
            real: zero(),
            imaginary,
        })
    } else {
        None
    };
    if let Some(mut value) = axis {
        if complement {
            value.real = one().subtract(&value.real, bits + 64)?;
            value.imaginary = value.imaginary.negate();
        }
        return Ok(value);
    }
    let r = norm(z)?;
    if r.is_zero() {
        return Ok(Complex::real(if complement { one() } else { zero() }));
    }
    // Bound cancellation in the Taylor sum by additional working bits
    // proportional to |z|². Stop before an enormous input can request
    // an unbounded dense series, independently of the caller's budget.
    let top = balls::top(&r);
    if top > 8 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let square_bound = 1_i64 << (2 * top).max(0);
    let bits_work = bits + 32 + 4 * square_bound as u64;
    let epsilon = Dyadic::power_of_two(-((bits + 12) as i64));
    let square = product(z, z, bits_work, run)?;
    let square = if positive {
        square
    } else {
        Complex {
            real: square.real.negate(),
            imaginary: square.imaginary.negate(),
        }
    };
    let mut sum = Complex::real(zero());
    let mut term = z.clone();
    for j in 0..4 * square_bound + 4 * bits as i64 + 64 {
        run.check()?;
        if j >= 2 * square_bound {
            let tail = norm(&term)?.multiply_by_power_of_two(1)?;
            if tail <= epsilon {
                // On the real and imaginary axes every omitted term
                // is on the same axis, so keep the other component exact.
                if !upper(&z.real)?.is_zero() {
                    sum.real = widen(sum.real, &tail)?;
                }
                if !upper(&z.imaginary)?.is_zero() {
                    sum.imaginary = widen(sum.imaginary, &tail)?;
                }
                let scale = integer(2).divide(
                    &pi_ball(bits_work, run)?.square_root(bits_work, run)?,
                    bits_work,
                    run,
                )?;
                let mut re = sum.real.multiply(&scale, bits_work, run)?;
                let mut im = sum.imaginary.multiply(&scale, bits_work, run)?;
                if complement {
                    re = one().subtract(&re, bits_work)?;
                    im = im.negate();
                }
                return Ok(Complex {
                    real: re,
                    imaginary: im,
                });
            }
        }
        sum.real = sum.real.add(&term.real, bits_work)?;
        sum.imaginary = sum.imaginary.add(&term.imaginary, bits_work)?;
        let ratio = integer(2 * j + 1).divide(&integer((j + 1) * (2 * j + 3)), bits_work, run)?;
        term = product(&term, &square, bits_work, run)?;
        term.real = term.real.multiply(&ratio, bits_work, run)?;
        term.imaginary = term.imaginary.multiply(&ratio, bits_work, run)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}
