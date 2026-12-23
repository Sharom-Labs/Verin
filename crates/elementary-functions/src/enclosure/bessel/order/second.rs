//! Order partials of Y and K, including the removable integer orders.

use super::super::{
    Family, norm, scaled, second_integer_bases, sine_and_cosine, small_integer, value,
};
use super::{
    Complex, Dyadic, Error, Jet, Run, Series, add, digamma_box, gamma_box, half, indeterminate,
    lower, negate, pi_ball, product, quotient, real, slit_log,
};
use crate::enclosure::intervals::upper;

pub(super) fn partial(
    x: &Complex,
    nu: &Complex,
    bits: u64,
    modified: bool,
    run: &Run,
) -> Result<Complex, Error> {
    let w = bits + 24;
    if let Some(n) = small_integer(nu) {
        if lower(&x.real)? <= Dyadic::ZERO {
            slit_log(x, w, run)?;
        }
        return at_integer(x, n, bits, modified, run);
    }
    let pi = Complex::real(pi_ball(w, run)?);
    let (sin, cos) = sine_and_cosine(&product(nu, &pi, w, run)?, w, run)?;
    let inverse_sin = quotient(&real(1), &sin, w, run)?;
    let series = Series::new(x, bits + 4, modified, run)?;
    let negative = negate(nu);
    let (plus_seed, minus_seed) =
        if lower(&nu.real)? > Dyadic::ZERO && upper(&nu.real)? < Dyadic::ONE {
            let (a, b) = reflected_seeds(nu, &sin, &cos, &pi, w, run)?;
            (Some(a), Some(b))
        } else if lower(&negative.real)? > Dyadic::ZERO && upper(&negative.real)? < Dyadic::ONE {
            let (a, b) = reflected_seeds(&negative, &negate(&sin), &cos, &pi, w, run)?;
            (Some(b), Some(a))
        } else {
            (None, None)
        };
    let a = series.sum(nu, plus_seed, true, run)?;
    let b = series.sum(&negative, minus_seed, true, run)?;
    // Differentiate the numerator and subtract (π cos(πν)) times
    // its normalized quotient before dividing again by sin(πν).
    let (numerator, slope) = if modified {
        (
            add(&b.value, &negate(&a.value), w)?,
            negate(&add(&a.slope, &b.slope, w)?),
        )
    } else {
        let numerator = add(&product(&cos, &a.value, w, run)?, &negate(&b.value), w)?;
        let trig_slope = product(&product(&pi, &sin, w, run)?, &a.value, w, run)?;
        let slope = add(&product(&cos, &a.slope, w, run)?, &b.slope, w)?;
        (numerator, add(&slope, &negate(&trig_slope), w)?)
    };
    let normalized = product(&numerator, &inverse_sin, w, run)?;
    let correction = product(&product(&pi, &cos, w, run)?, &normalized, w, run)?;
    let partial = product(&add(&slope, &negate(&correction), w)?, &inverse_sin, w, run)?;
    if modified {
        half(&product(&pi, &partial, w, run)?)
    } else {
        Ok(partial)
    }
}

/// 1/Γ(1−a) = Γ(1+a) sin(πa)/(πa). Differentiate this identity and
/// reverse the sign for the derivative in the argument 1−a. The chart
/// avoids division by a box meeting zero and shares one gamma and psi.
fn reflected_seeds(
    a: &Complex,
    sin: &Complex,
    cos: &Complex,
    pi: &Complex,
    w: u64,
    run: &Run,
) -> Result<(Jet, Jet), Error> {
    let z = add(&real(1), a, w)?;
    let gamma = gamma_box(&z, w, run)?;
    let psi = digamma_box(&z, w, run)?;
    let inverse_gamma = quotient(&real(1), &gamma, w, run)?;
    let positive = Jet {
        slope: negate(&product(&inverse_gamma, &psi, w, run)?),
        value: inverse_gamma,
    };
    let inverse_a = quotient(&real(1), a, w, run)?;
    let truncated = product(&gamma, &inverse_a, w, run)?;
    let negative_value = product(&truncated, &quotient(sin, pi, w, run)?, w, run)?;
    let negative = Jet {
        slope: add(
            &product(&negative_value, &add(&inverse_a, &negate(&psi), w)?, w, run)?,
            &negate(&product(&truncated, cos, w, run)?),
            w,
        )?,
        value: negative_value,
    };
    Ok((positive, negative))
}

fn at_integer(x: &Complex, n: i64, bits: u64, modified: bool, run: &Run) -> Result<Complex, Error> {
    if n.unsigned_abs() > 64 {
        return Err(indeterminate());
    }
    let m = n.abs();
    let w = bits + 32;
    let family = if modified { Family::K } else { Family::Y };
    let mut direction = real(0);
    if m > 0 {
        let (mut previous, current) = if norm(x)? <= super::integer(8) {
            second_integer_bases(x, modified, m > 1, w, run)?
        } else {
            let previous = value(family, x, &real(0), bits + 12, run)?;
            let current = if m > 1 {
                Some(value(family, x, &real(1), bits + 12, run)?)
            } else {
                None
            };
            (previous, current)
        };
        let mut prior_direction = real(0);
        direction = quotient(&previous, x, w, run)?;
        if let Some(mut current) = current {
            let two_over_x = quotient(&real(2), x, w, run)?;
            for k in 1..m {
                run.check()?;
                let weight = product(&real(k), &two_over_x, w, run)?;
                let signed = |z| if modified { z } else { negate(&z) };
                let derivative_term = product(&two_over_x, &current, w, run)?;
                let homogeneous_term = product(&weight, &direction, w, run)?;
                let next_direction = add(
                    &add(&derivative_term, &homogeneous_term, w)?,
                    &signed(prior_direction),
                    w,
                )?;
                prior_direction = direction;
                direction = next_direction;
                if k + 1 < m {
                    let next = add(&product(&weight, &current, w, run)?, &signed(previous), w)?;
                    previous = current;
                    current = next;
                }
            }
        }
    }
    // For K, `direction` is ∂ν Kν itself. For Y, it is ∂ν Yν + π Jν/2.
    // By order reflection each starts at zero, and differentiation of the
    // adjacent-order recurrence at zero gives the first step F₀/x.
    if n < 0 {
        direction = negate(&direction);
    }
    if !modified {
        let pi = pi_ball(w, run)?;
        let j = value(Family::J, x, &real(m), bits + 12, run)?;
        direction = add(&direction, &negate(&half(&scaled(&j, &pi, w, run)?)?), w)?;
        if n < 0 && n % 2 != 0 {
            direction = negate(&direction);
        }
    }
    Ok(direction)
}
