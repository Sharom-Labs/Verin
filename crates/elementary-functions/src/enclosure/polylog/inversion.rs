//! Inversion of the positive integer polylogarithm outside the unit disk.

use verin_arithmetic::Dyadic;
use verin_execution::Run;
use verin_kernel::Error;

use super::{Complex, add, negate, quotient, real, slit_log, sum_on_disk};
use crate::enclosure::{
    balls::{exact, scale},
    constants::pi_ball,
    euler_maclaurin::even_coefficients,
    gamma::scaled,
    integrals::{integer, product},
};

/// Let L=Log(−z). The inversion identity adds Li_n(z) and (−1)^n Li_n(1/z)
/// to give −(2πi)^n B_n(1/2 + L/(2πi))/n!. Centering the Bernoulli
/// polynomial makes all coefficients of its expansion in L real:
/// coefficient of L^(n−k)/(n−k)! is (2πi)^k(2^(1−k)−1)B_k/k!.
/// The logarithm and the reciprocal series each enforce their own chart.
pub(super) fn enclose(z: &Complex, n: i64, bits: u64, run: &Run) -> Result<Complex, Error> {
    let w = bits + 48;
    let logarithm = slit_log(&negate(z), w, run)?;
    let inverse = quotient(&real(1), z, w, run)?;
    let reflected = sum_on_disk(&inverse, &real(n), bits + 8, run, false)?;
    let two_pi = scale(&pi_ball(w, run)?, 1)?;
    let step = two_pi.multiply(&two_pi, w, run)?.negate();
    let one = exact(Dyadic::ONE);
    let mut even_power = one.clone();
    let mut scaled_log_powers = vec![real(1)];
    for j in 1..=n {
        let last = scaled_log_powers.last().expect("constant term exists");
        let inverse_j = one.divide(&exact(integer(j)), w, run)?;
        scaled_log_powers.push(scaled(
            &product(last, &logarithm, w, run)?,
            &inverse_j,
            w,
            run,
        )?);
    }
    let mut polynomial = scaled_log_powers[n as usize].clone();
    for (j, bernoulli) in even_coefficients((n / 2) as usize, w, run)?
        .iter()
        .enumerate()
        .skip(1)
    {
        run.check()?;
        let k = 2 * j as i64;
        even_power = even_power.multiply(&step, w, run)?;
        let centered = scale(&one, 1 - k)?.subtract(&one, w)?;
        let factor = bernoulli
            .multiply(&centered, w, run)?
            .multiply(&even_power, w, run)?;
        polynomial = add(
            &polynomial,
            &scaled(&scaled_log_powers[(n - k) as usize], &factor, w, run)?,
            w,
        )?;
    }
    let reflected = if n % 2 == 0 {
        negate(&reflected)
    } else {
        reflected
    };
    add(&reflected, &negate(&polynomial), w)
}
