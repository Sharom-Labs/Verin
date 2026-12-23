//! Truncated Laplace moments for the growing Airy solution on the real ray.

use verin_arithmetic::Dyadic;
use verin_execution::Run;
use verin_kernel::Error;

use super::{Complex, add, power, product, quotient, real};
use crate::enclosure::{
    complex::exp,
    constants::pi_ball,
    gamma::widened,
    integrals::{integer, norm},
    intervals::{is_real, lower},
};

/// Both I_{±1/3}(z), normalized by exp(z)/sqrt(2πz), have a Laplace
/// moment representation with a = 1/2 ± 1/3:
/// ∫₀^{2z} exp(-t) t^(a-1) (1-t/(2z))^(a-1) dt / Γ(a).
/// The full moments of the binomial expansion are symmetric in a and 1-a.
pub(super) fn bi_tail(x: &Complex, w: u64, run: &Run) -> Result<Option<Complex>, Error> {
    if !is_real(x) || lower(&x.real)? < integer(32) {
        return Ok(None);
    }
    let div = |n, d| quotient(&real(n), &real(d), w, run);
    let half = div(1, 2)?;
    let z = product(&div(2, 3)?, &power(x, &div(3, 2)?, w, run)?, w, run)?;
    // Require a comfortably large z before using the common full moments.
    // This also bounds n ≤ z for every partial sum attempted below.
    if lower(&z.real)? < integer(4 * (w as i64 + 32)) {
        return Ok(None);
    }
    let twice_z = add(&z, &z, w)?;
    let mut term = real(1);
    let mut sum = term.clone();
    let target = Dyadic::power_of_two(-(w as i64) + 8);
    // The discarded integral on [z, 2z] is at most 6 z exp(-z), using
    // Γ(a) > 1/(3a) and integrating (2z-t)^(a-1) exactly. Since z≥2,
    // z exp(-z) ≤ exp(-z/2). Extending each retained moment from z to
    // infinity costs at most 2 exp(-z/2): bound one half of exp(-t)
    // by exp(-z/2) and integrate the other half; (a)_k / z^k ≤ 1.
    let remote = Dyadic::power_of_two(-2 * (w as i64 + 32));
    for n in 1..=256_i64 {
        run.check()?;
        // (n-1+a)(n-a) = ((6n-3)^2 - 4)/36 for either order.
        let shifted = 6 * n - 3;
        term = product(
            &term,
            &quotient(&div(shifted * shifted - 4, 36 * n)?, &twice_z, w, run)?,
            w,
            run,
        )?;
        // For 0≤t≤z, Taylor's remainder has a factor (1-u)^(-b-n)
        // with b=1-a∈(0,1) and 0≤u≤1/2, hence at most 2^(n+1).
        let remainder = norm(&term)?
            .multiply_by_power_of_two(n + 1)?
            .add(&remote.multiply(&integer(6 + 2 * n), run)?)?;
        if remainder <= target {
            let normalized = widened(sum, &remainder, true)?;
            let root_pi_z = power(
                &product(&Complex::real(pi_ball(w, run)?), &twice_z, w, run)?,
                &half,
                w,
                run,
            )?;
            let root_x = power(&quotient(x, &real(3), w, run)?, &half, w, run)?;
            let weight = quotient(
                &product(&root_x, &exp(&z, w, run)?, w, run)?,
                &root_pi_z,
                w,
                run,
            )?;
            return product(&add(&weight, &weight, w)?, &normalized, w, run).map(Some);
        }
        sum = add(&sum, &term, w)?;
    }
    Ok(None)
}
