//! Airy functions as two certified entire hypergeometric series.

use verin_arithmetic::ArithmeticError;
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    complete_gamma::gamma_box,
    complex::Complex,
    gamma::{add, negate, power, quotient, real},
    hypergeometric::pfq,
    integrals::product,
    intervals::{check, is_zero},
    {decode, encode, invalid, precision},
};

fn airy(x: &Complex, bi: bool, w: u64, run: &Run) -> Result<Complex, Error> {
    let ratio = |n, d| quotient(&real(n), &real(d), w, run);
    // Ai(x) = sqrt(x/3) K_(1/3)(2 x^(3/2)/3) / π on this part
    // of the principal sector. This avoids cancellation of two large 0F1 terms.
    if !bi
        && super::intervals::lower(&x.real)? >= super::integrals::integer(8)
        && super::intervals::magnitude(&x.imaginary)? <= super::intervals::lower(&x.real)?
    {
        let argument = product(&ratio(2, 3)?, &power(x, &ratio(3, 2)?, w, run)?, w, run)?;
        if let Some(k) = super::bessel::modified_second_tail(&argument, &ratio(1, 3)?, w, run)? {
            let root = power(&quotient(x, &real(3), w, run)?, &ratio(1, 2)?, w, run)?;
            let pi = Complex::real(super::constants::pi_ball(w, run)?);
            return quotient(&product(&root, &k, w, run)?, &pi, w, run);
        }
    }
    let a = ratio(2, 3)?;
    let scale = |a: &Complex| product(&power(&real(3), a, w, run)?, &gamma_box(a, w, run)?, w, run);
    let denominator = scale(&a)?;
    let (u, v) = if is_zero(&x.real) && is_zero(&x.imaginary) {
        (quotient(&real(1), &denominator, w, run)?, real(0))
    } else {
        let x2 = product(x, x, w, run)?;
        let z = quotient(&product(&x2, x, w, run)?, &real(9), w, run)?;
        let u = quotient(
            &pfq(&z, &[], std::slice::from_ref(&a), w, run)?,
            &denominator,
            w,
            run,
        )?;
        let b = ratio(1, 3)?;
        let f = pfq(&z, &[], &[add(&real(1), &b, w)?], w, run)?;
        let v = quotient(&product(x, &f, w, run)?, &scale(&b)?, w, run)?;
        (u, v)
    };
    if bi {
        product(
            &power(&real(3), &ratio(1, 2)?, w, run)?,
            &add(&u, &v, w)?,
            w,
            run,
        )
    } else {
        add(&u, &negate(&v), w)
    }
}

fn evaluate(ctx: &Ctx<'_>, args: &[Value], bi: bool) -> Result<Value, Error> {
    let [p, x] = args else {
        return Err(invalid("expected the precision and argument"));
    };
    let bits = precision(Some(p))?;
    let x = decode(x)?;
    check(&x.real)?;
    check(&x.imaginary)?;
    if bits > 448 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    Ok(encode(&airy(&x, bi, bits + 48, ctx.run())?))
}

pub(crate) fn airy_ai(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    evaluate(ctx, args, false)
}

pub(crate) fn airy_bi(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    evaluate(ctx, args, true)
}
