//! Lerch transcendent by its absolutely convergent disk series.

use verin_arithmetic::{ArithmeticError, Dyadic};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    balls::exact,
    complex::Complex,
    gamma::{add, negate, power, real, widened},
    integrals::{integer, norm, product},
    intervals::{check, is_real, lower, magnitude, quotient_up, root, upper},
    {decode, encode, invalid, precision},
};

fn lerch(z: &Complex, s: &Complex, a: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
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
    if radius >= Dyadic::ONE || a_min <= Dyadic::ZERO {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let mut sum = real(0);
    let mut z_power = real(1);
    let s_size = norm(s)?;
    let negative_s = negate(s);
    let margin = Dyadic::ONE.subtract(&radius)?;
    let four_s = s_size.multiply_by_power_of_two(2)?;
    let tolerance = Dyadic::power_of_two(-(bits as i64) - 8);
    for n in 0..512 {
        run.check()?;
        let t = add(a, &real(n), w)?;
        let term = product(&z_power, &power(&t, &negative_s, w, run)?, w, run)?;
        sum = add(&sum, &term, w)?;
        // When q <= (1-r)/4, exp(q) <= 1+2q, so r*exp(q) <= (1+r)/2.
        // Thus the sum after the current term is at most 2*abs(term)/(1-r).
        if four_s <= margin.multiply(&a_min.add(&integer(n))?, run)? {
            let error = quotient_up(&norm(&term)?.multiply_by_power_of_two(1)?, &margin, run)?;
            if error <= tolerance {
                return widened(sum, &error, is_real(z) && is_real(s) && is_real(a));
            }
        }
        if radius == Dyadic::ZERO {
            return Ok(sum);
        }
        z_power = product(&z_power, z, w, run)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}

pub(crate) fn lerch_transcendent(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [p, z, s, a] = args else {
        return Err(invalid("expected precision, argument, s and a"));
    };
    let bits = precision(Some(p))?;
    let z = decode(z)?;
    let s = decode(s)?;
    let a = decode(a)?;
    for x in [&z, &s, &a] {
        check(&x.real)?;
        check(&x.imaginary)?;
    }
    Ok(encode(&lerch(&z, &s, &a, bits, ctx.run())?))
}
