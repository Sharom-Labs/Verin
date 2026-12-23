//! Euler's convergent change of variable for positive real polylog orders.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic};
use verin_execution::Run;
use verin_kernel::Error;

use super::{
    Complex, add, is_real, lower, negate, norm, power, product, quotient, quotient_up, real,
    widened,
};
use crate::enclosure::intervals::product_up;

pub(super) fn enclose(z: &Complex, s: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    if !is_real(s) || lower(&s.real)?.signum() <= 0 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let w = bits + 36;
    let u = quotient(&negate(z), &add(&real(1), &negate(z), w)?, w, run)?;
    let q = norm(&u)?;
    if q >= Dyadic::ONE {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let gap = Dyadic::ONE.subtract(&q)?;
    let tolerance = Dyadic::power_of_two(-(bits as i64) - 10);
    let first_omitted_limit = tolerance.multiply(&gap, run)?;
    // Li_s(z) = -Σ u^k Δ^(k−1) f(1), u=z/(z−1), f(j)=j^(−s),
    // with Δf(j)=f(j)−f(j+1). In the positive real Mellin integral the
    // finite difference inserts (1−exp(−t))^(k−1), so the coefficients
    // lie in [0,1]. Summing the remaining geometric series is rigorous.
    let mut q_power = q.clone();
    let mut truncation = None;
    for n in 0..=192 {
        run.check()?;
        if q_power <= first_omitted_limit {
            truncation = Some((n, quotient_up(&q_power, &gap, run)?));
            break;
        }
        q_power = product_up(&q_power, &q, run)?;
    }
    let Some((count, tail)) = truncation else {
        return Err(ArithmeticError::NotDetermined.into());
    };
    // The finite differences can amplify roundoff by 2^count.
    let w = w + count as u64;
    let u = quotient(&negate(z), &add(&real(1), &negate(z), w)?, w, run)?;
    let mut differences = Vec::<Ball>::with_capacity(count);
    let minus_s = negate(s);
    let half = s.real.is_exact() && s.real.midpoint() == &Dyadic::power_of_two(-1);
    for j in 1..=count {
        run.check()?;
        let base = real(j as i64);
        let coefficient = if half {
            real(1)
                .real
                .divide(&base.real.square_root(w, run)?, w, run)?
        } else {
            power(&base, &minus_s, w, run)?.real
        };
        differences.push(coefficient);
    }
    let mut coefficients = Vec::with_capacity(count);
    for len in (1..=count).rev() {
        run.check()?;
        coefficients.push(Complex::real(differences[0].clone()));
        for j in 1..len {
            differences[j - 1] = differences[j - 1].subtract(&differences[j], w)?;
        }
    }
    let mut sum = real(0);
    for coefficient in coefficients.iter().rev() {
        run.check()?;
        sum = product(&u, &add(coefficient, &sum, w)?, w, run)?;
    }
    widened(negate(&sum), &tail, is_real(z))
}
