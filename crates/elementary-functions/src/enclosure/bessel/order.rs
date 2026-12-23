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
    let w = bits + 20;
    let a = add(nu, &real(1), w)?;
    if is_zero(&x.real) && is_zero(&x.imaginary) && lower(&nu.real)? > Dyadic::ZERO {
        return Ok(real(0));
    }
    let x = half(x)?;
    let log = slit_log(&x, w, run)?;
    let mut z = product(&x, &x, w, run)?;
    if !modified {
        z = negate(&z);
    }
    let prefactor = exp(&product(nu, &log, w, run)?, w, run)?;
    let (mut term, mut derivative, mut sum, next) = if lower(&a.real)? > Dyadic::ZERO {
        let term = quotient(&prefactor, &gamma_box(&a, w, run)?, w, run)?;
        let derivative = product(
            &term,
            &add(&log, &negate(&digamma_box(&a, w, run)?), w)?,
            w,
            run,
        )?;
        (term, derivative.clone(), derivative, 1)
    } else {
        reciprocal_gamma_prefix(&a, &z, &log, prefactor, w, run)?
    };
    let four_z = norm(&z)?.multiply_by_power_of_two(2)?;
    let tolerance = Dyadic::power_of_two(-(bits as i64) - 8);
    for n in next..=512 {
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

/// Move to a right-half-plane gamma argument, then multiply backwards
/// through the reciprocal-gamma recurrence. This keeps its simple zeros
/// intact and never divides by a parameter that could be zero.
fn reciprocal_gamma_prefix(
    a: &Complex,
    z: &Complex,
    log: &Complex,
    mut power: Complex,
    w: u64,
    run: &Run,
) -> Result<(Complex, Complex, Complex, i64), Error> {
    let mut k = 0;
    let mut shifted = a.clone();
    while lower(&shifted.real)? <= Dyadic::ZERO {
        run.check()?;
        k += 1;
        if k > 64 {
            return Err(indeterminate());
        }
        shifted = add(a, &real(k), w)?;
    }
    let mut g = quotient(&real(1), &gamma_box(&shifted, w, run)?, w, run)?;
    let mut dg = negate(&product(&g, &digamma_box(&shifted, w, run)?, w, run)?);
    let mut reciprocal = vec![(g.clone(), dg.clone())];
    for j in (0..k).rev() {
        run.check()?;
        let shift = add(a, &real(j), w)?;
        dg = add(&g, &product(&shift, &dg, w, run)?, w)?;
        g = product(&shift, &g, w, run)?;
        reciprocal.push((g.clone(), dg.clone()));
    }
    let (mut term, mut derivative, mut sum) = (real(0), real(0), real(0));
    for (j, (g, dg)) in reciprocal.into_iter().rev().enumerate() {
        run.check()?;
        if j > 0 {
            power = quotient(&product(&power, z, w, run)?, &real(j as i64), w, run)?;
        }
        term = product(&power, &g, w, run)?;
        derivative = add(
            &product(&term, log, w, run)?,
            &product(&power, &dg, w, run)?,
            w,
        )?;
        sum = add(&sum, &derivative, w)?;
    }
    Ok((term, derivative, sum, k + 1))
}
