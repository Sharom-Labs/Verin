//! Lerch transcendent by certified defining-disk and left Euler series.

use verin_arithmetic::{ArithmeticError, Dyadic};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, ErrorKind, Value};

use super::{
    balls::exact,
    complex::Complex,
    gamma::{add, negate, power, real, widened},
    integrals::{integer, norm, product},
    intervals::{check, is_real, lower, magnitude, quotient_up, root, upper},
    {decode, encode, invalid, precision},
};

mod euler;

fn lerch(
    z: &Complex,
    s: &Complex,
    a: &Complex,
    bits: u64,
    run: &Run,
    order_partial: bool,
) -> Result<Complex, Error> {
    if bits > 448 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let w = bits + 40;
    let mut radius = norm(z)?;
    if radius >= Dyadic::ONE && !is_real(z) {
        // A rectangle can lie inside the disk even when its 1-norm exceeds one.
        let re = magnitude(&z.real)?;
        let im = magnitude(&z.imaginary)?;
        let square = re.multiply(&re, run)?.add(&im.multiply(&im, run)?)?;
        radius = upper(&root(&exact(square), w, run)?)?;
    }
    let a_min = lower(&a.real)?;
    if a_min <= Dyadic::ZERO {
        return Err(ArithmeticError::NotDetermined.into());
    }
    if radius >= Dyadic::ONE {
        return euler::enclose(z, s, a, bits, run, order_partial);
    }
    // The defining disk route gets slow near -1; on the overlapping
    // left chart its Euler image is bounded away from the unit circle.
    if upper(&z.real)? <= Dyadic::power_of_two(-1).negate() {
        match euler::enclose(z, s, a, bits, run, order_partial) {
            Ok(value) => return Ok(value),
            Err(error) if error.kind == ErrorKind::PrecisionNotReached => {}
            Err(error) => return Err(error),
        }
    }
    let mut sum = real(0);
    let mut z_power = real(1);
    let s_size = norm(s)?;
    let negative_s = negate(s);
    let margin = Dyadic::ONE.subtract(&radius)?;
    let four_s = s_size.multiply_by_power_of_two(2)?;
    let half_margin = margin.multiply_by_power_of_two(-1)?;
    let tolerance = Dyadic::power_of_two(-(bits as i64) - 8);
    for n in 0..512 {
        run.check()?;
        let t = add(a, &real(n), w)?;
        let log = if order_partial {
            Some(super::hooks::log(&t, w, run)?)
        } else {
            None
        };
        let weight = if let Some(log) = &log {
            super::hooks::exp(&product(&negative_s, log, w, run)?, w, run)?
        } else {
            power(&t, &negative_s, w, run)?
        };
        let term = product(&z_power, &weight, w, run)?;
        sum = if let Some(log) = &log {
            add(&sum, &negate(&product(&term, log, w, run)?), w)?
        } else {
            add(&sum, &term, w)?
        };
        if radius == Dyadic::ZERO {
            return Ok(sum);
        }
        let real_min = a_min.add(&integer(n))?;
        // When q <= (1-r)/4, exp(q) <= 1+2q, so r*exp(q) <= (1+r)/2.
        // The resulting geometric majorant also bounds the partial: the
        // logarithm at n+j has magnitude <= |Log(a+n)|+j/(Re(a)+n).
        if four_s <= margin.multiply(&real_min, run)? {
            let geometric = quotient_up(&norm(&term)?, &half_margin, run)?;
            let error = if let Some(log) = &log {
                let moment =
                    quotient_up(&Dyadic::ONE, &real_min.multiply(&half_margin, run)?, run)?;
                geometric.multiply(&norm(log)?.add(&moment)?, run)?
            } else {
                geometric
            };
            if error <= tolerance {
                return widened(sum, &error, is_real(z) && is_real(s) && is_real(a));
            }
        }
        z_power = product(&z_power, z, w, run)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}

pub(crate) fn lerch_transcendent(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [p, z, s, a] = args else {
        return Err(invalid("expected precision, argument, s and a"));
    };
    evaluate(ctx, p, z, s, a, false)
}

pub(crate) fn lerch_order_partial(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [p, Value::Integer(index), z, s, a] = args else {
        return Err(invalid(
            "expected a precision, coordinate, and three scalar boxes",
        ));
    };
    if index.to_i64() != Some(2) {
        return Err(ArithmeticError::NotDetermined.into());
    }
    evaluate(ctx, p, z, s, a, true)
}

fn evaluate(
    ctx: &Ctx<'_>,
    p: &Value,
    z: &Value,
    s: &Value,
    a: &Value,
    order_partial: bool,
) -> Result<Value, Error> {
    let bits = precision(Some(p))?;
    let z = decode(z)?;
    let s = decode(s)?;
    let a = decode(a)?;
    for x in [&z, &s, &a] {
        check(&x.real)?;
        check(&x.imaginary)?;
    }
    Ok(encode(&lerch(&z, &s, &a, bits, ctx.run(), order_partial)?))
}
