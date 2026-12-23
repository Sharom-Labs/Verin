//! Certified order derivatives of the first-kind cylindrical Bessel series.

use super::{
    Complex, Ctx, Dyadic, Error, Run, Value, add, gamma_box, half, indeterminate, lower, negate,
    norm, product, quotient, real, slit_log, widened,
};
use crate::enclosure::{
    complete_gamma::digamma_box,
    hooks::exp,
    integrals::integer,
    intervals::{check, is_real, is_zero, quotient_up},
    {decode, encode, invalid, precision},
};

pub(crate) fn cylindrical_j_order(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    evaluate(ctx, args, false)
}

pub(crate) fn cylindrical_i_order(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    evaluate(ctx, args, true)
}

fn evaluate(ctx: &Ctx<'_>, args: &[Value], modified: bool) -> Result<Value, Error> {
    let [p, Value::Integer(index), x, order] = args else {
        return Err(invalid(
            "expected a precision, coordinate, and two scalar boxes",
        ));
    };
    let bits = precision(Some(p))?;
    if index.to_i64() != Some(2) || bits > 448 {
        return Err(indeterminate());
    }
    let x = decode(x)?;
    let order = decode(order)?;
    for coordinate in [&x.real, &x.imaginary, &order.real, &order.imaginary] {
        check(coordinate)?;
    }
    Ok(encode(&partial(&x, &order, bits, modified, ctx.run())?))
}

fn partial(
    x: &Complex,
    nu: &Complex,
    bits: u64,
    modified: bool,
    run: &Run,
) -> Result<Complex, Error> {
    let w = bits + 48;
    let a = add(nu, &real(1), w)?;
    if lower(&a.real)? <= Dyadic::ZERO {
        return Err(indeterminate());
    }
    if is_zero(&x.real) && is_zero(&x.imaginary) && lower(&nu.real)? > Dyadic::ZERO {
        return Ok(real(0));
    }
    let x = half(x)?;
    let log = slit_log(&x, w, run)?;
    let mut z = product(&x, &x, w, run)?;
    if !modified {
        z = negate(&z);
    }
    let mut term = quotient(
        &exp(&product(nu, &log, w, run)?, w, run)?,
        &gamma_box(&a, w, run)?,
        w,
        run,
    )?;
    let mut derivative = product(
        &term,
        &add(&log, &negate(&digamma_box(&a, w, run)?), w)?,
        w,
        run,
    )?;
    let mut sum = derivative.clone();
    let four_z = norm(&z)?.multiply_by_power_of_two(2)?;
    let tolerance = Dyadic::power_of_two(-(bits as i64) - 8);
    for n in 1..=512 {
        run.check()?;
        let shifted = add(nu, &real(n), w)?;
        let floor = lower(&shifted.real)?;
        if floor > Dyadic::ZERO && four_z <= floor.multiply(&integer(n), run)? {
            // ||1/(ν+n)||₁ <= 2/Re(ν+n). Subsequent term ratios then
            // have norm <= 1/2. For j omitted steps the derivative
            // is bounded by 2^(-j) * (||u|| + 2j*||t||/Re(ν+n)).
            let weighted = quotient_up(&norm(&term)?.multiply_by_power_of_two(2)?, &floor, run)?;
            let error = norm(&derivative)?.add(&weighted)?;
            if error <= tolerance {
                return widened(sum, &error, is_real(&x) && is_real(nu));
            }
        }
        let ratio = quotient(&z, &product(&shifted, &real(n), w, run)?, w, run)?;
        let correction = quotient(&term, &shifted, w, run)?;
        derivative = product(&ratio, &add(&derivative, &negate(&correction), w)?, w, run)?;
        term = product(&ratio, &term, w, run)?;
        sum = add(&sum, &derivative, w)?;
    }
    Err(indeterminate())
}
