//! Certified principal dilogarithm using Bernoulli expansion in
//! t = -log(1-z), reflection near one, and inversion outside the disk.

use verin_arithmetic::{ArithmeticError, Dyadic};
use verin_execution::Run;
use verin_kernel::Error;

use super::{
    complex::Complex,
    constants::pi_ball,
    euler_maclaurin::even_coefficients,
    gamma::{add, negate, quotient, real, scaled, widened},
    integrals::{integer, norm, product, slit_log},
    intervals::{is_real, lower, positive, square},
};

pub(super) fn enclose(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let w = bits + 32;
    let d = add(&real(1), &negate(z), w)?;
    let log_d = slit_log(&d, w, run)?;
    if positive(&z.real)? && norm(&d)? <= Dyadic::power_of_two(-1) {
        let log_z = slit_log(z, w, run)?;
        let value = in_log_coordinate(&negate(&log_z), bits, run)?;
        let logs = product(&log_z, &log_d, w, run)?;
        return add(&zeta_two(w, run)?, &negate(&add(&logs, &value, w)?), w);
    }
    let abs_square = square(&z.real, w, run)?.add(&square(&z.imaginary, w, run)?, w, run)?;
    if lower(&abs_square)? > Dyadic::ONE {
        let inv = quotient(&real(1), z, w, run)?;
        let log_neg = slit_log(&negate(z), w, run)?;
        let correction = quotient(&product(&log_neg, &log_neg, w, run)?, &real(2), w, run)?;
        // The inversion image is strictly inside the disk, so the same
        // principal evaluation only needs the log-coordinate or reflection.
        let inverse_value = on_closed_disk(&inv, bits, run)?;
        return Ok(negate(&add(
            &add(&zeta_two(w, run)?, &correction, w)?,
            &inverse_value,
            w,
        )?));
    }
    in_log_coordinate(&negate(&log_d), bits, run)
}

fn on_closed_disk(z: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let w = bits + 32;
    let d = add(&real(1), &negate(z), w)?;
    let log_d = slit_log(&d, w, run)?;
    if positive(&z.real)? && norm(&d)? <= Dyadic::power_of_two(-1) {
        let log_z = slit_log(z, w, run)?;
        let value = in_log_coordinate(&negate(&log_z), bits, run)?;
        let logs = product(&log_z, &log_d, w, run)?;
        add(&zeta_two(w, run)?, &negate(&add(&logs, &value, w)?), w)
    } else {
        in_log_coordinate(&negate(&log_d), bits, run)
    }
}

fn zeta_two(w: u64, run: &Run) -> Result<Complex, Error> {
    let pi = pi_ball(w, run)?;
    Ok(Complex::real(pi.multiply(&pi, w, run)?.divide(
        &real(6).real,
        w,
        run,
    )?))
}

fn in_log_coordinate(t: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let w = bits + 32;
    let r = norm(t)?;
    // If r ≤ 3·2^-j, the Bernoulli bound |B₂k|/(2k)! ≤ 4/6^(2k)
    // gives at most 4r·2^(-2(j+1)k) in term k. Summing the geometric
    // tail, even for j=0 and r=3, gives ≤16·2^(-2(j+1)(n+1)).
    let mut scale_bits = 8;
    while r > integer(3).multiply_by_power_of_two(-scale_bits)? {
        if scale_bits == 0 {
            return Err(ArithmeticError::NotDetermined.into());
        }
        scale_bits -= 1;
    }
    let rate = 2 * (scale_bits + 1);
    let n = (bits + 16).div_ceil(rate as u64) as usize;
    let radius = Dyadic::power_of_two(4 - rate * (n as i64 + 1));
    let t2 = product(t, t, w, run)?;
    let mut sum = add(t, &negate(&quotient(&t2, &real(4), w, run)?), w)?;
    let mut power = t.clone();
    for (k, coefficient) in even_coefficients(n, w, run)?.iter().enumerate().skip(1) {
        run.check()?;
        power = product(&power, &t2, w, run)?;
        let term = scaled(&power, coefficient, w, run)?;
        sum = add(&sum, &quotient(&term, &real(2 * k as i64 + 1), w, run)?, w)?;
    }
    widened(sum, &radius, is_real(t))
}
