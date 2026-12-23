//! Bounded Laplace moments for the growing modified cylindrical function.

use verin_arithmetic::Dyadic;
use verin_execution::Run;
use verin_kernel::Error;

use super::{Complex, add, half, negate, power, product, quotient, real, widened};
use crate::enclosure::{
    complex::exp,
    constants::pi_ball,
    integrals::{integer, norm},
    intervals::{is_real, lower, upper},
};

/// For a = ν + 1/2 > 0, Iν(x) sqrt(2πx) exp(-x) is the integral
/// of exp(-t) t^(a−1) (1−t/(2x))^(a−1) / Γ(a) from 0 to 2x.
/// Approximate the first half by integrated binomial terms. Bound the
/// remaining half and the extension of each retained moment separately.
pub(super) fn modified_first_tail(
    x: &Complex,
    nu: &Complex,
    w: u64,
    run: &Run,
) -> Result<Option<Complex>, Error> {
    let split_bound = 4 * (w as i64 + 32);
    if !is_real(x) || !is_real(nu) || lower(&x.real)? < integer(split_bound) {
        return Ok(None);
    }
    let a = add(nu, &half(&real(1))?, w)?;
    if lower(&a.real)?.signum() <= 0 || upper(&a.real)? > integer(65) {
        return Ok(None);
    }
    let twice_x = add(x, x, w)?;
    let order_squared = product(nu, nu, w, run)?;
    let mut term = real(1);
    let mut sum = term.clone();
    let target = Dyadic::power_of_two(-(w as i64) + 12);
    let remote = Dyadic::power_of_two(-split_bound / 2);
    // For a≥1 drop the factor (1−t/(2x))^(a−1) on [x,2x] and
    // split exp(-t) in half, giving at most 2^a exp(-x/2). For
    // 0<a<1, t/(2x)≥1/2 and Γ(a)≥1/(3a) bound the remote piece by
    // 6x^a exp(-x) ≤ 6 exp(-x/2). The extension of each retained
    // moment to infinity contributes at most |term_k| 2^(a+k)
    // times exp(-x/2), again by splitting the exponential.
    let mut remote_factor = Dyadic::power_of_two(66).add(&integer(6))?;
    for n in 1..=256_i64 {
        run.check()?;
        let shifted = half(&real(2 * n - 1))?;
        let numerator = add(
            &product(&shifted, &shifted, w, run)?,
            &negate(&order_squared),
            w,
        )?;
        let denominator = product(&real(n), &twice_x, w, run)?;
        term = product(&term, &quotient(&numerator, &denominator, w, run)?, w, run)?;
        let bound = norm(&term)?;
        // Taylor's Nth derivative has the factor (1-u)^(a−1−N).
        // For 0≤u≤1/2 and a>0 its magnitude is at most 2^(N+1).
        let error = bound
            .multiply_by_power_of_two(n + 1)?
            .add(&remote_factor.multiply(&remote, run)?)?;
        if error <= target {
            let normalized = widened(sum, &error, true)?;
            let root = power(
                &product(&Complex::real(pi_ball(w, run)?), &twice_x, w, run)?,
                &half(&real(1))?,
                w,
                run,
            )?;
            let weight = quotient(&exp(x, w, run)?, &root, w, run)?;
            return product(&weight, &normalized, w, run).map(Some);
        }
        remote_factor = remote_factor.add(&bound.multiply_by_power_of_two(65 + n)?)?;
        sum = add(&sum, &term, w)?;
    }
    Ok(None)
}
