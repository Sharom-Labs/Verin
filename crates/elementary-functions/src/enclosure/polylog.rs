//! Certified polylogarithm enclosures on the defining disk and special cases.

use verin_arithmetic::{ArithmeticError, Dyadic};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, ErrorKind, Value};

use super::{
    complex::Complex,
    gamma::{add, binary, negate, power, quotient, real, widened},
    integrals::{integer, norm, product, slit_log},
    intervals::{
        check, is_exactly, is_real, is_zero, lower, magnitude, negative, positive, quotient_up,
        root, square, upper,
    },
    zeta,
};

pub(crate) fn polylog(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, enclose)
}

fn enclose(z: &Complex, s: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    for component in [&s.real, &s.imaginary, &z.real, &z.imaginary] {
        check(component)?;
    }
    if bits > 512 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let w = bits + 32;
    let real_inputs = is_real(s) && is_real(z);
    if is_real(z) && is_zero(&z.real) {
        return Ok(real(0));
    }
    if is_real(z) && is_exactly(&z.real, 1) && lower(&s.real)? > Dyadic::ONE {
        // The convergent endpoint value does not imply a derivative there.
        return zeta::enclose(s, &real(1), bits, run);
    }
    let one_minus_z = add(&real(1), &negate(z), w)?;
    if !positive(&one_minus_z.real)? && !positive(&z.imaginary)? && !negative(&z.imaginary)? {
        return Err(ArithmeticError::NotDetermined.into());
    }
    if is_real(s) && is_exactly(&s.real, 0) {
        return quotient(z, &one_minus_z, w, run);
    }
    if is_real(s) && is_exactly(&s.real, 1) {
        return Ok(negate(&slit_log(&one_minus_z, w, run)?));
    }
    if is_real(s) && is_exactly(&s.real, 2) && norm(z)? >= Dyadic::power_of_two(-1) {
        match super::dilogarithm::enclose(z, bits, run) {
            Ok(value) => return Ok(value),
            Err(error) if error.kind == ErrorKind::PrecisionNotReached => {}
            Err(error) => return Err(error),
        }
    }
    if is_real(z) && is_exactly(&z.real, -1) {
        // Li_s(-1) = (2^(1-s) - 1) ζ(s), with the pole at s=1 removable.
        let factor = add(
            &power(&real(2), &add(&real(1), &negate(s), w)?, w, run)?,
            &real(-1),
            w,
        )?;
        return product(&factor, &zeta::enclose(s, &real(1), w, run)?, w, run);
    }

    let q = if is_real(z) {
        magnitude(&z.real)?
    } else {
        let r2 = square(&z.real, w, run)?.add(&square(&z.imaginary, w, run)?, w)?;
        upper(&root(&r2, w, run)?)?
    };
    if q >= Dyadic::ONE {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let sr = lower(&s.real)?;
    let Some(m) = (0..=128).find(|k| sr >= integer(-k)) else {
        return Err(ArithmeticError::NotDetermined.into());
    };
    let abs_tol = Dyadic::power_of_two(-(bits as i64 + 8));
    let gap = Dyadic::ONE.subtract(&q)?;
    let half_gap = gap.multiply_by_power_of_two(-1)?;
    let mut sum = real(0);
    let mut z_power = z.clone();
    let minus_s = negate(s);
    for k in 1..=2048 {
        run.check()?;
        let term = product(&z_power, &power(&real(k), &minus_s, w, run)?, w, run)?;
        // For n >= k the ratio is <= q exp(m/k). If m/k <= (1-q)/4,
        // use exp(t) <= 1 + 2t for 0 <= t <= 1/4 to get <= 1-half_gap.
        if integer(4 * m) <= gap.multiply(&integer(k), run)? {
            let radius = quotient_up(&norm(&term)?, &half_gap, run)?;
            if radius <= abs_tol {
                return widened(sum, &radius, real_inputs);
            }
        }
        sum = add(&sum, &term, w)?;
        z_power = product(&z_power, z, w, run)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}
