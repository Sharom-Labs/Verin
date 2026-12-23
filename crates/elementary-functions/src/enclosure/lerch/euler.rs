//! Euler continuation of the Lerch sum into the left argument chart.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic};
use verin_execution::Run;
use verin_kernel::Error;

use super::super::{
    balls::one,
    complex::Complex,
    gamma::{add, negate, power, quotient, real, widened},
    hooks::log,
    integrals::{norm, product},
    intervals::{is_real, lower, product_up, quotient_up},
};

pub(super) fn enclose(
    z: &Complex,
    s: &Complex,
    a: &Complex,
    bits: u64,
    run: &Run,
    order_partial: bool,
) -> Result<Complex, Error> {
    if !is_real(s) || !is_real(a) || lower(&s.real)?.signum() <= 0 || lower(&a.real)?.signum() <= 0
    {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let w = bits + 36;
    let mapped = |w| quotient(&negate(z), &add(&real(1), &negate(z), w)?, w, run);
    let u = mapped(w)?;
    let q = norm(&u)?;
    if q >= Dyadic::ONE {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let minus_s = negate(s);
    // With u=z/(z−1), the Mellin integral expands in u(1−exp(−t)).
    // The kth coefficient is Δ^k f(a) (f(v)=v^(−s)) and has magnitude
    // at most a^(−s), since the inserted factor is between zero and one.
    let size = norm(&power(a, &minus_s, w, run)?)?;
    let bound = if order_partial {
        // The differentiated measure introduces log(t)−ψ(s). Under
        // the Gamma(s, rate a) density its mean is −log a and its
        // variance is ψ₁(s) ≤ 1/s²+1/s ≤ (1+1/s)².
        let inv = quotient_up(&Dyadic::ONE, &lower(&s.real)?, run)?;
        let log_a = norm(&log(a, w, run)?)?;
        size.multiply(&Dyadic::ONE.add(&inv)?.add(&log_a)?, run)?
    } else {
        size
    };
    let gap = Dyadic::ONE.subtract(&q)?;
    let tolerance = Dyadic::power_of_two(-(bits as i64) - 10);
    let limit = tolerance.multiply(&gap, run)?;
    let mut first_omitted = bound;
    let mut count = 0;
    while first_omitted > limit && count < 192 {
        run.check()?;
        first_omitted = product_up(&first_omitted, &q, run)?;
        count += 1;
    }
    if first_omitted > limit {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let tail = quotient_up(&first_omitted, &gap, run)?;
    // Forward differencing can amplify rounding by 2^count.
    let w = w + count as u64;
    let u = mapped(w)?;
    let mut differences = Vec::<Ball>::with_capacity(count);
    let half = s.real.is_exact() && s.real.midpoint() == &Dyadic::power_of_two(-1);
    let unit = s.real.is_exact() && s.real.midpoint() == &Dyadic::ONE;
    let square = s.real.is_exact() && s.real.midpoint() == &Dyadic::power_of_two(1);
    for j in 0..count {
        run.check()?;
        let v = add(a, &real(j as i64), w)?;
        let log_v = if order_partial || (!half && !unit && !square) {
            Some(log(&v, w, run)?)
        } else {
            None
        };
        let weight = if half {
            one().divide(&v.real.square_root(w, run)?, w, run)?
        } else if unit {
            one().divide(&v.real, w, run)?
        } else if square {
            one().divide(&v.real.multiply(&v.real, w, run)?, w, run)?
        } else if let Some(log_v) = &log_v {
            super::super::hooks::exp(&product(&minus_s, log_v, w, run)?, w, run)?.real
        } else {
            unreachable!("non-special order needs the logarithm");
        };
        differences.push(if order_partial {
            weight.multiply(
                &log_v.expect("partial needs the logarithm").real.negate(),
                w,
                run,
            )?
        } else {
            weight
        });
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
        sum = add(coefficient, &product(&u, &sum, w, run)?, w)?;
    }
    let normalized = widened(sum, &tail, is_real(z))?;
    product(&add(&real(1), &negate(&u), w)?, &normalized, w, run)
}
