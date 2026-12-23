//! Certified cylindrical Bessel functions on the principal sheet.

use verin_arithmetic::{ArithmeticError, Dyadic};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    balls::scale,
    complete_gamma::gamma_box,
    complex::{Complex, sine_and_cosine},
    constants::pi_ball,
    gamma::{add, binary, negate, power, quotient, real, scaled, small_integer, widened},
    hypergeometric::pfq,
    integrals::{euler_mascheroni, norm, product, slit_log, undefined},
    intervals::{is_real, lower},
};

mod growing;
mod order;
pub(crate) use order::{
    cylindrical_i_order, cylindrical_j_order, cylindrical_k_order, cylindrical_y_order,
    hankel_first_order, hankel_second_order, spherical_j_order, spherical_y_order,
};

#[derive(Clone, Copy)]
pub(super) enum Family {
    J,
    I,
    Y,
    K,
}

fn indeterminate() -> Error {
    ArithmeticError::NotDetermined.into()
}

fn half(x: &Complex) -> Result<Complex, Error> {
    Ok(Complex {
        real: scale(&x.real, -1)?,
        imaginary: scale(&x.imaginary, -1)?,
    })
}

fn first(x: &Complex, nu: &Complex, modified: bool, w: u64, run: &Run) -> Result<Complex, Error> {
    let mut negative = false;
    let nu = if let Some(n) = small_integer(nu) {
        if n < 0 {
            negative = !modified && n % 2 != 0;
            real(-n)
        } else {
            nu.clone()
        }
    } else {
        if is_real(nu) && nu.real.is_exact() && nu.real.midpoint().exponent() >= 0 {
            // A large integer outside the working limit is still not a gamma pole.
            return Err(indeterminate());
        }
        nu.clone()
    };
    if small_integer(x) == Some(0) {
        if small_integer(&nu) == Some(0) {
            return Ok(real(1));
        }
        if lower(&nu.real)? > Dyadic::ZERO {
            return Ok(real(0));
        }
        return Err(indeterminate());
    }
    let x = half(x)?;
    let mut z = product(&x, &x, w, run)?;
    if !modified {
        z = negate(&z);
    }
    let a = add(&nu, &real(1), w)?;
    let series = pfq(&z, &[], std::slice::from_ref(&a), w, run)?;
    let numerator = product(&power(&x, &nu, w, run)?, &series, w, run)?;
    let value = quotient(&numerator, &gamma_box(&a, w, run)?, w, run)?;
    Ok(if negative { negate(&value) } else { value })
}

/// Return the harmonic-weighted order-zero series S and x*S' with a
/// geometric tail once the adjacent ratios of both streams are below 1/2.
fn harmonic_series(
    x: &Complex,
    modified: bool,
    slope: bool,
    w: u64,
    run: &Run,
) -> Result<(Complex, Complex), Error> {
    let half_x = half(x)?;
    let mut z = product(&half_x, &half_x, w, run)?;
    if !modified {
        z = negate(&z);
    }
    let size = norm(&z)?;
    let real_output = is_real(x);
    let target = Dyadic::power_of_two(-(w as i64) + 6);
    let eight_times_size = size.multiply_by_power_of_two(3)?;
    let mut h = real(0);
    let mut term = real(1);
    let (mut s, mut t) = (real(0), real(0));
    for k in 1..=512_i64 {
        run.check()?;
        h = add(&h, &quotient(&real(1), &real(k), w, run)?, w)?;
        term = quotient(&product(&term, &z, w, run)?, &real(k * k), w, run)?;
        let delta_s = product(&term, &h, w, run)?;
        s = add(&s, &delta_s, w)?;
        let delta_t = if slope {
            let delta = product(&delta_s, &real(2 * k), w, run)?;
            t = add(&t, &delta, w)?;
            Some(delta)
        } else {
            None
        };
        let next_square = super::integrals::integer((k + 1) * (k + 1));
        if next_square >= eight_times_size {
            let es = norm(&delta_s)?;
            let et = delta_t
                .as_ref()
                .map(norm)
                .transpose()?
                .unwrap_or(Dyadic::ZERO);
            if es <= target && et <= target {
                return Ok((widened(s, &es, real_output)?, widened(t, &et, real_output)?));
            }
        }
    }
    Err(indeterminate())
}

fn second_integer_bases(
    x: &Complex,
    modified: bool,
    need_one: bool,
    w: u64,
    run: &Run,
) -> Result<(Complex, Option<Complex>), Error> {
    let l = add(
        &slit_log(&half(x)?, w, run)?,
        &Complex::real(euler_mascheroni(w, run)?),
        w,
    )?;
    let (s, t) = harmonic_series(x, modified, need_one, w, run)?;
    let f0 = first(x, &real(0), modified, w, run)?;
    let l_times_f0 = product(&l, &f0, w, run)?;
    let zero = if modified {
        add(&s, &negate(&l_times_f0), w)?
    } else {
        add(&l_times_f0, &negate(&s), w)?
    };
    let normalizer = if modified {
        real(1)
    } else {
        quotient(&real(2), &Complex::real(pi_ball(w, run)?), w, run)?
    };
    let zero = product(&normalizer, &zero, w, run)?;
    if !need_one {
        return Ok((zero, None));
    }
    let f1 = first(x, &real(1), modified, w, run)?;
    let l_times_f1 = product(&l, &f1, w, run)?;
    let one = add(
        &l_times_f1,
        &quotient(
            &if modified {
                add(&f0, &negate(&t), w)?
            } else {
                add(&t, &negate(&f0), w)?
            },
            x,
            w,
            run,
        )?,
        w,
    )?;
    Ok((zero, Some(product(&normalizer, &one, w, run)?)))
}

fn second_integer(
    x: &Complex,
    n: i64,
    modified: bool,
    w: u64,
    run: &Run,
) -> Result<Complex, Error> {
    if n.unsigned_abs() > 64 {
        return Err(indeterminate());
    }
    let (mut previous, current) = second_integer_bases(x, modified, n != 0, w, run)?;
    let Some(mut current) = current else {
        return Ok(previous);
    };
    for k in 1..n.abs() {
        run.check()?;
        let recursive = product(&quotient(&real(2 * k), x, w, run)?, &current, w, run)?;
        let next = if modified {
            add(&recursive, &previous, w)?
        } else {
            add(&recursive, &negate(&previous), w)?
        };
        previous = current;
        current = next;
    }
    if !modified && n < 0 && n % 2 != 0 {
        current = negate(&current);
    }
    Ok(current)
}

fn second(x: &Complex, nu: &Complex, modified: bool, w: u64, run: &Run) -> Result<Complex, Error> {
    if small_integer(x) == Some(0) {
        if is_real(nu) {
            return Err(undefined(
                "the origin is excluded from the principal second-kind Bessel function",
            ));
        }
        return Err(indeterminate());
    }
    if let Some(n) = small_integer(nu) {
        return second_integer(x, n, modified, w, run);
    }
    // Verify the sheet even when an uncertain order box happens to
    // contain an integer or a connection numerator is small.
    slit_log(x, w, run)?;
    let pi = pi_ball(w, run)?;
    let (sn, cs) = sine_and_cosine(&scaled(nu, &pi, w, run)?, w, run)?;
    let positive = first(x, nu, modified, w, run)?;
    let negative = first(x, &negate(nu), modified, w, run)?;
    if modified {
        let numerator = add(&negative, &negate(&positive), w)?;
        let twice_sin = add(&sn, &sn, w)?;
        quotient(&scaled(&numerator, &pi, w, run)?, &twice_sin, w, run)
    } else {
        quotient(
            &add(&product(&cs, &positive, w, run)?, &negate(&negative), w)?,
            &sn,
            w,
            run,
        )
    }
}

// Certified elementary bases at half-integer orders. These paths avoid
// cancellation between separately rounded I values in tiny K tails.
fn half_integer(
    family: Family,
    x: &Complex,
    twice_order: i64,
    w: u64,
    run: &Run,
) -> Result<Complex, Error> {
    let pi = Complex::real(pi_ball(w, run)?);
    let two_pi = if matches!(family, Family::K) {
        half(&pi)?
    } else {
        quotient(&real(2), &pi, w, run)?
    };
    // The principal square root of c/x for c>0 is valid on x's slit plane.
    let factor = power(&quotient(&two_pi, x, w, run)?, &half(&real(1))?, w, run)?;
    let (mut previous, mut current) = match family {
        Family::J => {
            let (sin, cos) = sine_and_cosine(x, w, run)?;
            (cos, sin)
        }
        Family::Y => {
            let (sin, cos) = sine_and_cosine(x, w, run)?;
            (sin, negate(&cos))
        }
        Family::K => {
            let tail = super::complex::exp(&negate(x), w, run)?;
            (tail.clone(), tail)
        }
        Family::I => {
            let pos = super::complex::exp(x, w, run)?;
            let neg = super::complex::exp(&negate(x), w, run)?;
            (
                half(&add(&pos, &neg, w)?)?,
                half(&add(&pos, &negate(&neg), w)?)?,
            )
        }
    };
    if twice_order == -1 {
        return product(&factor, &previous, w, run);
    }
    for k in 0..(twice_order.abs() - 1) / 2 {
        run.check()?;
        let term = product(&quotient(&real(2 * k + 1), x, w, run)?, &current, w, run)?;
        let next = match family {
            Family::J | Family::Y => add(&term, &negate(&previous), w)?,
            Family::I => add(&previous, &negate(&term), w)?,
            Family::K => add(&previous, &term, w)?,
        };
        previous = current;
        current = next;
    }
    product(&factor, &current, w, run)
}

/// On the principal slit plane and for real ν≥0, write Kν as
///
/// sqrt(π/(2x)) exp(-x) / Γ(ν+1/2)
///   ∫₀∞ exp(-t) t^(ν-1/2) (1+t/(2x))^(ν-1/2) dt.
///
/// The normalized Taylor remainder after N terms is bounded by the
/// absolute first omitted term for N ≥ ν−1/2: along the segment in
/// Taylor's integral remainder |1+u t/(2x)|≥1 and the exponent in
/// the Nth derivative is nonpositive. On the left where |Im(x)|≥|Re(x)|,
/// the geometric distance is at least |Im(x)|/|x|≥1/2 instead, so
/// use a factor 2^(N+1) in the remainder bound. This is a remainder bound,
/// not an assumption that the large-argument expansion converges.
pub(super) fn modified_second_tail(
    x: &Complex,
    nu: &Complex,
    w: u64,
    run: &Run,
) -> Result<Option<Complex>, Error> {
    if !is_real(nu) {
        return Ok(None);
    }
    let abs_lower = |b: &verin_arithmetic::Ball| b.midpoint().abs().subtract(b.radius());
    let im = abs_lower(&x.imaginary)?;
    if abs_lower(&x.real)?.max(im.clone()) < super::integrals::integer(16) {
        return Ok(None);
    }
    let left = lower(&x.real)? < Dyadic::ZERO;
    if left && im < super::intervals::magnitude(&x.real)? {
        return Ok(None);
    }
    let nu = if lower(&nu.real)? >= Dyadic::ZERO {
        nu.clone()
    } else if super::intervals::upper(&nu.real)? <= Dyadic::ZERO {
        negate(nu)
    } else {
        return Ok(None);
    };
    let max_order = super::intervals::upper(&nu.real)?;
    if max_order > super::integrals::integer(64) {
        return Ok(None);
    }
    let twice_x = add(x, x, w)?;
    let nu_square = product(&nu, &nu, w, run)?;
    let mut term = real(1);
    let mut sum = real(1);
    let mut previous_bound = None;
    let target = Dyadic::power_of_two(-(w as i64) + 12);
    for n in 1..=256_i64 {
        run.check()?;
        let shifted = half(&real(2 * n - 1))?;
        let numerator = add(
            &nu_square,
            &negate(&product(&shifted, &shifted, w, run)?),
            w,
        )?;
        let denominator = product(&real(n), &twice_x, w, run)?;
        term = product(&term, &quotient(&numerator, &denominator, w, run)?, w, run)?;
        if super::integrals::integer(n) >= max_order {
            let remainder = norm(&term)?.multiply_by_power_of_two(if left { n + 1 } else { 0 })?;
            if remainder <= target {
                let pi = Complex::real(pi_ball(w, run)?);
                let root = power(&quotient(&pi, &twice_x, w, run)?, &half(&real(1))?, w, run)?;
                let weight = product(&root, &super::complex::exp(&negate(x), w, run)?, w, run)?;
                return product(&weight, &widened(sum, &remainder, is_real(x))?, w, run).map(Some);
            }
            if previous_bound.is_some_and(|last| remainder >= last) {
                return Ok(None);
            }
            previous_bound = Some(remainder);
        }
        sum = add(&sum, &term, w)?;
    }
    Ok(None)
}

/// H¹_ν(x) = (2/πi) exp(-πiν/2) K_ν(-ix) near the positive axis.
/// The phase and rotations are exact operations on rectangular boxes.
pub(super) fn outgoing_tail(
    x: &Complex,
    nu: &Complex,
    w: u64,
    run: &Run,
) -> Result<Option<Complex>, Error> {
    if lower(&x.real)? < super::integrals::integer(16) || !is_real(nu) {
        return Ok(None);
    }
    let rotated = Complex {
        real: x.imaginary.clone(),
        imaginary: x.real.negate(),
    };
    let Some(k) = modified_second_tail(&rotated, nu, w, run)? else {
        return Ok(None);
    };
    let pi = pi_ball(w, run)?;
    let angle = half(&scaled(nu, &pi, w, run)?)?;
    let (s, c) = sine_and_cosine(&angle, w, run)?;
    let phase = Complex {
        real: s.real.negate(),
        imaginary: c.real.negate(),
    };
    let factor = quotient(&real(2), &Complex::real(pi), w, run)?;
    product(&product(&k, &phase, w, run)?, &factor, w, run).map(Some)
}

pub(super) fn value(
    family: Family,
    x: &Complex,
    nu: &Complex,
    bits: u64,
    run: &Run,
) -> Result<Complex, Error> {
    if bits > 448 {
        return Err(indeterminate());
    }
    let w = bits + 48;
    // Reuse the elementary form on the principal domain, while leaving
    // the exact origin handling to the ordinary routes below.
    if small_integer(x) != Some(0)
        && let Some(n) = small_integer(&add(nu, nu, w)?)
        && n % 2 != 0
        && (matches!(family, Family::K) || n >= -1)
        && n.unsigned_abs() <= 129
        && (matches!(family, Family::K)
            || n.unsigned_abs() == 1
            || norm(x)? >= super::integrals::integer(n.abs()))
    {
        slit_log(x, w, run)?;
        return half_integer(family, x, n, w, run);
    }
    if matches!(family, Family::I) {
        let reflected;
        let order = if let Some(n) = small_integer(nu)
            && n < 0
        {
            reflected = real(-n);
            &reflected
        } else {
            nu
        };
        if let Some(value) = growing::modified_first_tail(x, order, w, run)? {
            return Ok(value);
        }
    }
    if matches!(family, Family::K)
        && let Some(value) = modified_second_tail(x, nu, w, run)?
    {
        return Ok(value);
    }
    if matches!(family, Family::J | Family::Y)
        && is_real(x)
        && let Some(hankel) = outgoing_tail(x, nu, w, run)?
    {
        return Ok(Complex::real(if matches!(family, Family::J) {
            hankel.real
        } else {
            hankel.imaginary
        }));
    }
    match family {
        Family::J => first(x, nu, false, w, run),
        Family::I => first(x, nu, true, w, run),
        Family::Y => second(x, nu, false, w, run),
        Family::K => second(x, nu, true, w, run),
    }
}

pub(crate) fn bessel_first_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| {
        value(Family::J, x, nu, bits, run)
    })
}

pub(crate) fn bessel_second_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| {
        value(Family::Y, x, nu, bits, run)
    })
}

pub(crate) fn modified_bessel_first_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| {
        value(Family::I, x, nu, bits, run)
    })
}

pub(crate) fn modified_bessel_second_kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |x, nu, bits, run| {
        value(Family::K, x, nu, bits, run)
    })
}
