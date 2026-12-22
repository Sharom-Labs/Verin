//! Certified principal Hurwitz zeta enclosures via Euler–Maclaurin.

use verin_arithmetic::{ArithmeticError, Dyadic};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    balls::{exact, scale},
    complex::{self, Complex},
    constants::pi_ball,
    euler_maclaurin::even_coefficients,
    gamma::{add, binary, negate, power, quotient, real, scaled, small_integer, widened},
    integrals::{integer, norm, product, undefined},
    intervals::{check, is_exactly, is_real, lower, magnitude, upper},
    unary,
};

pub(crate) fn zeta_function(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    if args.len() == 2 {
        unary(ctx, args, |s, bits, run| enclose(s, &real(1), bits, run))
    } else {
        binary(ctx, args, enclose)
    }
}

pub(super) fn enclose(s: &Complex, a: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    for component in [&s.real, &s.imaginary, &a.real, &a.imaginary] {
        check(component)?;
    }
    if is_real(s) && is_exactly(&s.real, 1) {
        return Err(undefined("zeta has a simple pole at one"));
    }
    if bits <= 512 && is_real(a) && is_exactly(&a.real, 1) {
        if upper(&s.real)? < integer(-32) {
            return reflect_riemann(s, bits, run);
        }
        // For σ=inf Re(s)≥3 the Dirichlet-series tail is at most
        // 2^(-σ) + ∫₂^∞ x^(-σ) dx ≤ 2^(1-σ), even for nonreal s.
        let sigma = bits as i64 + 16;
        if lower(&s.real)? >= integer(sigma) {
            let radius = Dyadic::ONE.multiply_by_power_of_two(1 - sigma)?;
            return widened(real(1), &radius, is_real(s));
        }
    }
    let sr = lower(&s.real)?;
    if lower(&a.real)?.signum() <= 0 || sr < integer(-64) || bits > 512 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let w = bits + 48;
    let real_inputs = is_real(s) && is_real(a);
    if is_real(s) && is_exactly(&s.real, 0) {
        let half = Complex::real(scale(&exact(Dyadic::ONE), -1)?);
        return add(&half, &negate(a), w);
    }

    let p = (bits.div_ceil(5) + 3) as i64 + (0..=64).find(|k| sr >= integer(-k)).unwrap() / 2;
    let n = 2 * p + 8;
    let terminal = add(a, &real(n), w)?;
    let minus_s = negate(s);
    let mut sum = real(0);
    for k in 0..n {
        run.check()?;
        let base = add(a, &real(k), w)?;
        sum = add(&sum, &power(&base, &minus_s, w, run)?, w)?;
    }
    let first_power = power(&terminal, &minus_s, w, run)?;
    let integral = quotient(
        &product(&terminal, &first_power, w, run)?,
        &add(s, &real(-1), w)?,
        w,
        run,
    )?;
    sum = add(&sum, &integral, w)?;
    sum = add(
        &sum,
        &scaled(&first_power, &scale(&exact(Dyadic::ONE), -1)?, w, run)?,
        w,
    )?;

    let inverse = quotient(&real(1), &terminal, w, run)?;
    let inverse_square = product(&inverse, &inverse, w, run)?;
    let mut factor = s.clone();
    let mut tail_power = product(&first_power, &inverse, w, run)?;
    for (k, coefficient) in even_coefficients(p as usize, w, run)?
        .iter()
        .enumerate()
        .skip(1)
    {
        run.check()?;
        let term = product(&factor, &tail_power, w, run)?;
        sum = add(&sum, &scaled(&term, coefficient, w, run)?, w)?;
        let j = 2 * k as i64;
        factor = product(&factor, &add(s, &real(j - 1), w)?, w, run)?;
        if j != 2 * p {
            factor = product(&factor, &add(s, &real(j), w)?, w, run)?;
            tail_power = product(&tail_power, &inverse_square, w, run)?;
        }
    }

    let bound = remainder_bound(s, &terminal, &factor, p, w, run)?;
    widened(sum, &bound, real_inputs)
}

/// R = -(s)_(2p) ∫₀^∞ B̃_(2p)(t) (a+n+t)^(-s-2p) dt / (2p)!.
/// The normalized periodic Bernoulli function is bounded by 4/6^(2p).
/// Use |arg(a+n+t)| < 2 and |a+n+t| >= A+t, where A > 1 is a
/// lower bound on Re(a+n), to bound the remaining integral by
/// exp(2 sup |Im s|) A^-q / q, where q = inf Re s + 2p - 1 > 0.
fn remainder_bound(
    s: &Complex,
    terminal: &Complex,
    factor: &Complex,
    p: i64,
    w: u64,
    run: &Run,
) -> Result<Dyadic, Error> {
    let q = exact(lower(&s.real)?.add(&integer(2 * p - 1))?);
    let base = Complex::real(exact(lower(&terminal.real)?));
    let decay = power(&base, &Complex::real(q.negate()), w, run)?.real;
    let phase = super::exponential::exponential(
        &exact(magnitude(&s.imaginary)?.multiply_by_power_of_two(1)?),
        w,
        run,
    )?;
    let bound = exact(norm(factor)?)
        .multiply(&decay, w, run)?
        .multiply(&phase, w, run)?
        .divide(&q, w, run)?;
    upper(&scale(&bound, 2 - 5 * p)?).map_err(Into::into)
}

/// For Re(s)<-32, evaluate the functional equation entirely on the
/// regular right half-plane; no trigonometric factor is inverted.
fn reflect_riemann(s: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let w = bits + 48;
    let t = add(&real(1), &negate(s), w)?;
    let pi = pi_ball(w, run)?;
    let angle = scaled(&t, &scale(&pi, -1)?, w, run)?;
    let (_, cosine) = complex::sine_and_cosine(&angle, w, run)?;
    let gamma = super::complete_gamma::gamma_box(&t, bits, run)?;
    let zeta = enclose(&t, &real(1), bits, run)?;
    let power = power(&Complex::real(scale(&pi, 1)?), &negate(&t), w, run)?;
    let factors = product(&product(&power, &gamma, w, run)?, &cosine, w, run)?;
    scaled(
        &product(&factors, &zeta, w, run)?,
        &exact(integer(2)),
        w,
        run,
    )
}

/// The `first_partial_enclosure` hook accepts a one-based coordinate.
pub(crate) fn order_partial(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [bits, Value::Integer(index), boxes @ ..] = args else {
        return Err(super::invalid(
            "expected a precision, coordinate and scalar boxes",
        ));
    };
    if index.to_i64() != Some(1) {
        return Err(super::invalid("only the order partial uses this enclosure"));
    }
    let bits = super::precision(Some(bits))?;
    let [s, a @ ..] = boxes else {
        return Err(super::invalid("expected an order"));
    };
    let shift = match a {
        [] => real(1),
        [a] => super::decode(a)?,
        _ => return Err(super::invalid("expected an order and optional shift")),
    };
    Ok(super::encode(&enclose_order_partial(
        &super::decode(s)?,
        &shift,
        bits,
        ctx.run(),
    )?))
}

/// First order partial of Riemann/Hurwitz zeta. The value series and its
/// derivative use the same Euler–Maclaurin truncation. Cauchy's bound on
/// the differentiated remainder is applied on a radius-1/4 disk in s
/// about *each* point of the input box.
fn enclose_order_partial(s: &Complex, a: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    for component in [&s.real, &s.imaginary, &a.real, &a.imaginary] {
        check(component)?;
    }
    if is_real(s) && is_exactly(&s.real, 1) {
        return Err(undefined("zeta has a simple pole at one"));
    }
    if bits <= 512 && is_real(a) && is_exactly(&a.real, 1) && upper(&s.real)? < integer(-32) {
        return reflect_riemann_partial(s, bits, run);
    }
    let circle = Dyadic::power_of_two(-2);
    let larger = widened(s.clone(), &circle, false)?;
    let sr = lower(&larger.real)?;
    if lower(&a.real)?.signum() <= 0 || sr < integer(-64) || bits > 512 {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let compact = norm(s)? <= integer(4) && norm(a)? <= integer(4);
    let w = bits + if compact { 32 } else { 44 };
    let p = (bits.div_ceil(5) + 4) as i64 + (0..=64).find(|k| sr >= integer(-k)).unwrap() / 2;
    // On the compact chart fewer prefix terms still give a small
    // remainder. The same outward bound certifies either choice.
    let n = if compact { p + 4 } else { 2 * p + 8 };
    let terminal = add(a, &real(n), w)?;
    let minus_s = negate(s);
    let integer_order = small_integer(s).is_some();
    let powered = |base: &Complex, log: &Complex| {
        if integer_order {
            power(base, &minus_s, w, run)
        } else {
            super::hooks::exp(&product(&minus_s, log, w, run)?, w, run)
        }
    };
    let mut sum = real(0);
    for k in 0..n {
        run.check()?;
        let base = add(a, &real(k), w)?;
        let log = super::hooks::log(&base, w, run)?;
        let term = powered(&base, &log)?;
        sum = add(&sum, &negate(&product(&log, &term, w, run)?), w)?;
    }
    let terminal_log = super::hooks::log(&terminal, w, run)?;
    let terminal_power = powered(&terminal, &terminal_log)?;
    let reciprocal_pole = quotient(&real(1), &add(s, &real(-1), w)?, w, run)?;
    let integral = product(
        &product(&terminal, &terminal_power, w, run)?,
        &reciprocal_pole,
        w,
        run,
    )?;
    let slope = negate(&add(&terminal_log, &reciprocal_pole, w)?);
    sum = add(&sum, &product(&integral, &slope, w, run)?, w)?;
    let half = scale(&exact(Dyadic::ONE), -1)?;
    let half_power = scaled(&terminal_power, &half, w, run)?;
    sum = add(
        &sum,
        &negate(&product(&terminal_log, &half_power, w, run)?),
        w,
    )?;

    let inverse = quotient(&real(1), &terminal, w, run)?;
    let inverse_square = product(&inverse, &inverse, w, run)?;
    let mut tail = product(&terminal_power, &inverse, w, run)?;
    let mut rising = s.clone();
    let mut slope = real(1);
    let mut larger_rising = larger.clone();
    for (k, coefficient) in even_coefficients(p as usize, w, run)?
        .iter()
        .enumerate()
        .skip(1)
    {
        run.check()?;
        let factor = add(
            &slope,
            &negate(&product(&rising, &terminal_log, w, run)?),
            w,
        )?;
        sum = add(
            &sum,
            &scaled(&product(&factor, &tail, w, run)?, coefficient, w, run)?,
            w,
        )?;
        // Product rule works even at a zero of the rising factorial.
        let j = 2 * k as i64;
        for offset in (j - 1)..=j.min(2 * p - 1) {
            let factor = real(offset);
            let s_factor = add(s, &factor, w)?;
            slope = add(&product(&slope, &s_factor, w, run)?, &rising, w)?;
            rising = product(&rising, &s_factor, w, run)?;
            larger_rising = product(&larger_rising, &add(&larger, &factor, w)?, w, run)?;
        }
        tail = product(&tail, &inverse_square, w, run)?;
    }
    let bound = remainder_bound(&larger, &terminal, &larger_rising, p, w, run)?;
    // The first Cauchy derivative bound divides by the circle radius.
    widened(
        sum,
        &bound.multiply_by_power_of_two(2)?,
        is_real(s) && is_real(a),
    )
}

/// Differentiate the functional equation without dividing by its cosine
/// or zeta factors. With t=1−s, the derivative of cos(πt/2) with respect
/// to s is +(π/2)sin(πt/2), including at the trivial zeros.
fn reflect_riemann_partial(s: &Complex, bits: u64, run: &Run) -> Result<Complex, Error> {
    let w = bits + 48;
    let t = add(&real(1), &negate(s), w)?;
    let pi = pi_ball(w, run)?;
    let half_pi = scale(&pi, -1)?;
    let two_pi = Complex::real(scale(&pi, 1)?);
    let gamma = super::complete_gamma::gamma_box(&t, bits, run)?;
    let zeta = enclose(&t, &real(1), bits, run)?;
    let power = power(&two_pi, &negate(&t), w, run)?;
    let factor = scaled(
        &product(&power, &gamma, w, run)?,
        &exact(integer(2)),
        w,
        run,
    )?;
    if let Some(n) = small_integer(s)
        && n.rem_euclid(2) == 0
    {
        // At a trivial zero only the derivative of the cosine survives.
        let signed_half_pi = if n.rem_euclid(4) == 0 {
            half_pi
        } else {
            half_pi.negate()
        };
        return scaled(&product(&factor, &zeta, w, run)?, &signed_half_pi, w, run);
    }
    let angle = scaled(&t, &half_pi, w, run)?;
    let (sine, cosine) = complex::sine_and_cosine(&angle, w, run)?;
    let digamma = super::complete_gamma::digamma_box(&t, bits, run)?;
    let derivative = add(&super::hooks::log(&two_pi, w, run)?, &negate(&digamma), w)?;
    let derivative = add(
        &product(&cosine, &derivative, w, run)?,
        &scaled(&sine, &half_pi, w, run)?,
        w,
    )?;
    let sigma = bits as i64 + 16;
    let dzeta = if lower(&t.real)? >= integer(sigma) {
        // For σ ≥ 3, log(x) x^-σ decreases for x ≥ 2. The first
        // term plus the integral from 2 is bounded by 4⋅2^-σ using
        // log(2) < 1. Only use this absolute bound as a correction:
        // it need not estimate the tiny derivative relatively.
        widened(real(0), &Dyadic::power_of_two(2 - sigma), is_real(s))?
    } else {
        enclose_order_partial(&t, &real(1), bits, run)?
    };
    let difference = add(
        &product(&zeta, &derivative, w, run)?,
        &negate(&product(&cosine, &dzeta, w, run)?),
        w,
    )?;
    product(&factor, &difference, w, run)
}
