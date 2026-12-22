//! Certified enclosures of upper/lower incomplete gamma and generalized Ei.
use verin_arithmetic::{ArithmeticError, Ball, Dyadic};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    balls::{exact, one, top, widen, zero},
    complex::{self, Complex},
    decode, encode,
    integrals::{integer, norm, product, slit_log, undefined},
    intervals::{check, is_real, is_zero, lower, magnitude, upper},
    invalid, precision,
};

const MAX_SEGMENTS: usize = 4096;
const MAX_RADIUS_BITS: i64 = 12;

pub(crate) fn gamma_upper(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, a, bits, run| {
        if !zero_box(x) || small_integer(a).is_some_and(|n| (1..=128).contains(&n)) {
            return upper_gamma(x, a, bits, run);
        }
        if lower(&a.real)?.signum() <= 0 {
            return Err(ArithmeticError::NotDetermined.into());
        }
        // At zero with Re(a)>0 the complete integral splits at one.
        let w = bits + 24;
        let mid = real(1);
        add(
            &lower_gamma(&mid, a, w, run)?,
            &upper_gamma(&mid, a, w, run)?,
            w,
        )
    })
}

pub(crate) fn gamma_lower(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, lower_gamma)
}

pub(crate) fn generalized_exponential_integral(
    ctx: &Ctx<'_>,
    args: &[Value],
) -> Result<Value, Error> {
    binary(ctx, args, generalized)
}

pub(super) fn binary(
    ctx: &Ctx<'_>,
    args: &[Value],
    f: fn(&Complex, &Complex, u64, &Run) -> Result<Complex, Error>,
) -> Result<Value, Error> {
    let [p, x, a] = args else {
        return Err(invalid("expected the precision and two arguments"));
    };
    let bits = precision(Some(p))?;
    let x = decode(x)?;
    let a = decode(a)?;
    for part in [&x.real, &x.imaginary, &a.real, &a.imaginary] {
        check(part)?;
    }
    // The Taylor route has a bounded degree and segment count. Do not
    // allocate a very large rectangle to meet an unsupported precision.
    if bits > 1024 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    Ok(encode(&f(&x, &a, bits, ctx.run())?))
}

pub(super) fn real(n: i64) -> Complex {
    Complex::real(exact(integer(n)))
}

fn zero_box(x: &Complex) -> bool {
    is_zero(&x.real) && is_zero(&x.imaginary)
}

pub(super) fn small_integer(x: &Complex) -> Option<i64> {
    let r = x.real.midpoint();
    if !is_real(x) || !x.real.is_exact() || r.exponent() < 0 || top(r) > MAX_RADIUS_BITS {
        return None;
    }
    r.mantissa()
        .to_i64()?
        .checked_shl(r.exponent().try_into().ok()?)
}

pub(super) fn negate(x: &Complex) -> Complex {
    Complex {
        real: x.real.negate(),
        imaginary: x.imaginary.negate(),
    }
}

pub(super) fn add(x: &Complex, y: &Complex, bits: u64) -> Result<Complex, Error> {
    Ok(Complex {
        real: x.real.add(&y.real, bits)?,
        imaginary: x.imaginary.add(&y.imaginary, bits)?,
    })
}

pub(super) fn scaled(x: &Complex, y: &Ball, bits: u64, run: &Run) -> Result<Complex, Error> {
    Ok(Complex {
        real: x.real.multiply(y, bits, run)?,
        imaginary: x.imaginary.multiply(y, bits, run)?,
    })
}

pub(super) fn quotient(x: &Complex, y: &Complex, w: u64, run: &Run) -> Result<Complex, Error> {
    let divide = |a: &Ball, b: &Ball| {
        a.divide(b, w, run).map_err(|err| match err {
            ArithmeticError::DivisionByZero => ArithmeticError::NotDetermined,
            other => other,
        })
    };
    if is_real(y) {
        return Ok(Complex {
            real: divide(&x.real, &y.real)?,
            imaginary: divide(&x.imaginary, &y.real)?,
        });
    }
    let denominator = super::intervals::square(&y.real, w, run)?
        .add(&super::intervals::square(&y.imaginary, w, run)?, w)?;
    let conjugate = Complex {
        real: y.real.clone(),
        imaginary: y.imaginary.negate(),
    };
    let numerator = product(x, &conjugate, w, run)?;
    Ok(Complex {
        real: divide(&numerator.real, &denominator)?,
        imaginary: divide(&numerator.imaginary, &denominator)?,
    })
}

pub(super) fn power(x: &Complex, y: &Complex, w: u64, run: &Run) -> Result<Complex, Error> {
    if let Some(n) = small_integer(y) {
        let mut nabs = n.unsigned_abs();
        let mut base = x.clone();
        let mut value = real(1);
        while nabs > 0 {
            run.check()?;
            if nabs & 1 != 0 {
                value = product(&value, &base, w, run)?;
            }
            nabs >>= 1;
            if nabs > 0 {
                base = product(&base, &base, w, run)?;
            }
        }
        return if n < 0 {
            quotient(&real(1), &value, w, run)
        } else {
            Ok(value)
        };
    }
    let log = slit_log(x, w, run)?;
    complex::exp(&product(&log, y, w, run)?, w, run)
}

pub(super) fn widened(sum: Complex, error: &Dyadic, exact_real: bool) -> Result<Complex, Error> {
    Ok(Complex {
        real: widen(sum.real, error)?,
        imaginary: if exact_real {
            zero()
        } else {
            widen(sum.imaginary, error)?
        },
    })
}

fn upper_integer(z: &Complex, a: i64, w: u64, run: &Run) -> Result<Complex, Error> {
    // Horner form for (a-1)! * sum_{k=0}^{a-1} z^k/k!, avoiding a factorial
    // division and entirely avoiding a cut. In descending degree the
    // coefficients are 1, a-1, (a-1)(a-2), ..., (a-1)!.
    let mut coefficient = one();
    let mut sum = real(1);
    for k in (1..a).rev() {
        run.check()?;
        coefficient = coefficient.multiply(&exact(integer(k)), w, run)?;
        sum = add(
            &product(&sum, z, w, run)?,
            &Complex::real(coefficient.clone()),
            w,
        )?;
    }
    product(&sum, &complex::exp(&negate(z), w, run)?, w, run)
}

fn same_side_distance(x: &Ball) -> Result<Dyadic, Error> {
    Ok(lower(x)?.max(upper(x)?.negate()).max(Dyadic::ZERO))
}

/// On |v| <= 2h <= |c|/2, the analytic continuation of the center
/// integrand equals F(c) exp(-v + (a-1) Log(1+v/c)). Since |Log(1+v/c)|
/// < 1, Cauchy's estimate on this disk bounds each scaled Taylor
/// coefficient by |F(c)| exp(2h+|a-1|) 2^-k.
fn segment(
    c: &Complex,
    h: &Dyadic,
    order: &Complex,
    order_bound: i64,
    bits: u64,
    run: &Run,
) -> Result<(Complex, Dyadic), Error> {
    let h_ball = exact(h.clone());
    let radius = h.multiply_by_power_of_two(1)?;
    let radius_bound = (1_i64 << top(&radius).max(0)) + order_bound;
    let w = bits + 48 + 2 * radius_bound as u64;
    let exponent = complex::exp(&negate(c), w, run)?;
    let mut current = product(&power(c, order, w, run)?, &exponent, w, run)?;
    let mut previous = real(0);
    let mut sum = current.clone();
    let max_power = top(&norm(&current)?).max(0) + 2 * radius_bound;
    let degree = (bits as i64 + 16 + max_power + top(&radius).max(0)).max(2);
    if degree > 8192 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let mut factor = add(order, &negate(c), w)?;
    let half_squared = h_ball.multiply(&h_ball, w, run)?;
    for k in 1..=degree {
        run.check()?;
        let next = add(
            &scaled(&product(&factor, &current, w, run)?, &h_ball, w, run)?,
            &negate(&scaled(&previous, &half_squared, w, run)?),
            w,
        )?;
        let divisor = scaled(c, &exact(integer(k)), w, run)?;
        previous = current;
        current = quotient(&next, &divisor, w, run)?;
        if k % 2 == 0 {
            let term = quotient(&current, &real(k + 1), w, run)?;
            sum = add(&sum, &term, w)?;
        }
        factor = add(&factor, &real(-1), w)?;
    }
    let error = Dyadic::power_of_two(max_power - degree).multiply(&radius, run)?;
    Ok((scaled(&sum, &exact(radius), w, run)?, error))
}

fn magnitude_bound(value: &Dyadic) -> Result<i64, Error> {
    let exponent = top(value).max(0);
    if exponent > MAX_RADIUS_BITS {
        return Err(ArithmeticError::NotDetermined.into());
    }
    Ok(1_i64 << exponent)
}

fn upper_gamma(z: &Complex, a: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let w = bits + 24;
    if let Some(n @ 1..=128) = small_integer(a) {
        return upper_integer(z, n, w, run);
    }
    if zero_box(z) {
        return Err(ArithmeticError::NotDetermined.into());
    }
    // Verify branch membership for the whole argument. The ray from any
    // point in the box then stays in the same slit plane.
    slit_log(z, w, run)?;
    let order = add(a, &real(-1), w)?;
    let shape_bound = magnitude_bound(&norm(&order)?)?;
    let real_bound = magnitude_bound(&magnitude(&z.real)?)?;
    let imaginary_bound = magnitude_bound(&magnitude(&z.imaginary)?)?;
    let max_im_a = magnitude_bound(&magnitude(&a.imaginary)?)?;
    // Above L >= max(1, |Im z|, 2M), the tail is at most
    // 2 exp(2|Im a| - L) (2L)^M, with M >= max(0, Re(a)-1).
    let m = magnitude_bound(&upper(&order.real)?.max(Dyadic::ZERO))?;
    let mut limit = (2 * m).max(imaginary_bound).max(bits as i64 + 8);
    let tail_power = loop {
        run.check()?;
        let p = 1 + 4 * max_im_a + m * top(&integer(2 * limit)) - limit;
        if p <= -(bits as i64) - 8 {
            break p;
        }
        limit *= 2;
        if limit > 32768 {
            return Err(ArithmeticError::NotDetermined.into());
        }
    };
    let mut pending = vec![(Dyadic::ZERO, integer(limit + real_bound))];
    let mut sum = real(0);
    let mut error = Dyadic::power_of_two(tail_power);
    let mut count = 0;
    while let Some((left, right)) = pending.pop() {
        run.check()?;
        count += 1;
        if count > MAX_SEGMENTS {
            return Err(ArithmeticError::NotDetermined.into());
        }
        let middle = left.add(&right)?.multiply_by_power_of_two(-1)?;
        let h = right.subtract(&middle)?;
        let center = add(z, &Complex::real(exact(middle.clone())), w)?;
        let distance =
            same_side_distance(&center.real)?.max(same_side_distance(&center.imaginary)?);
        if h.multiply_by_power_of_two(2)? <= distance {
            let (value, remainder) = segment(&center, &h, &order, shape_bound, bits, run)?;
            sum = add(&sum, &value, w)?;
            error = error.add(&remainder)?;
        } else {
            pending.push((middle.clone(), right));
            pending.push((left, middle));
        }
    }
    widened(sum, &error, is_real(z) && is_real(a))
}

fn lower_gamma(z: &Complex, a: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let w = bits + 32;
    if small_integer(a).is_some_and(|n| n <= 0) {
        return Err(undefined(
            "lower incomplete gamma has a pole at nonpositive integer shape",
        ));
    }
    let int_shape = small_integer(a).is_some_and(|n| n > 0);
    if zero_box(z) && lower(&a.real)?.signum() > 0 {
        return Ok(real(0));
    }
    if !int_shape {
        slit_log(z, w, run)?;
    }
    let abs_z = norm(z)?;
    let z_bound = magnitude_bound(&abs_z)?;
    let a_bound = magnitude_bound(&norm(a)?)?;
    let w = w + 2 * z_bound as u64;
    let mut sum = real(0);
    let mut term = real(1);
    for k in 0..=(4 * z_bound + 2 * a_bound + 2 * bits as i64 + 64) {
        run.check()?;
        if k >= 2 * a_bound && k >= 2 * z_bound {
            // Re(a+k) >= k/2; |term_(j+1)| / |term_j| <= 1/2 for j>=k.
            // Bound the tail by four times |term_k| (omitting the factor 1/k).
            let tail = norm(&term)?.multiply_by_power_of_two(2)?;
            if tail <= Dyadic::power_of_two(-(bits as i64) - 12) {
                let series = widened(sum, &tail, is_real(z) && is_real(a))?;
                return product(&power(z, a, w, run)?, &series, w, run);
            }
        }
        sum = add(&sum, &quotient(&term, &add(a, &real(k), w)?, w, run)?, w)?;
        term = quotient(&product(&term, &negate(z), w, run)?, &real(k + 1), w, run)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}

fn generalized(z: &Complex, order: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let w = bits + 24;
    if zero_box(z) {
        if lower(&order.real)? > Dyadic::ONE {
            return quotient(&real(1), &add(order, &real(-1), w)?, w, run);
        }
        return Err(ArithmeticError::NotDetermined.into());
    }
    let shape = add(&real(1), &negate(order), w)?;
    let gamma = upper_gamma(z, &shape, w, run)?;
    let factor = power(z, &negate(&shape), w, run)?;
    product(&factor, &gamma, w, run)
}
