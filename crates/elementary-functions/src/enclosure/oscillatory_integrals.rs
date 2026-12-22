//! Real tails with integration-by-parts remainder bounds.

use verin_arithmetic::{Ball, Dyadic};
use verin_execution::Run;
use verin_kernel::Error;

use super::{
    balls::{exact, scale, widen, zero},
    complex::Complex,
    constants::pi_ball,
    integrals::{integer, product},
    intervals::{lower, magnitude, negative},
    trigonometric::sine_cosine,
};

pub(super) enum Primitive {
    Sine,
    Cosine,
    FresnelSine,
    FresnelCosine,
}

/// For the ordinary tails the phase variable is `v=x` and the weight is
/// `1/v`. For the Fresnel tails `v=πx²/2` and the weight is `1/√(2πv)`.
/// After k integrations by parts the error has the form of an oscillatory
/// integral with a positive decreasing weight f. One more integration by
/// parts bounds it by f(v) + ∫_v^∞ |f'| = 2 f(v). We only return a finite
/// truncation when this bound settles the requested work tolerance.
pub(super) fn real_tail(
    x: &Ball,
    bits: u64,
    run: &Run,
    primitive: Primitive,
) -> Result<Option<Complex>, Error> {
    super::intervals::check(x)?;

    let reflect = negative(x)?;
    let x = if reflect { x.negate() } else { x.clone() };
    if lower(&x)? < integer(24) || bits > 512 {
        return Ok(None);
    }
    let w = bits + 32;
    let fresnel = matches!(primitive, Primitive::FresnelSine | Primitive::FresnelCosine);
    let (phase, inverse_scale, mut weight) = if fresnel {
        let pi_x = pi_ball(w, run)?.multiply(&x, w, run)?;
        let twice_v = pi_x.multiply(&x, w, run)?;
        (
            scale(&twice_v, -1)?,
            exact(Dyadic::ONE).divide(&twice_v, w, run)?,
            exact(Dyadic::ONE).divide(&pi_x, w, run)?,
        )
    } else {
        let inv = exact(Dyadic::ONE).divide(&x, w, run)?;
        (x, inv.clone(), inv)
    };
    let epsilon = Dyadic::power_of_two(-(bits as i64 + 8));
    let mut sum = Complex::real(zero());
    for k in 0..768 {
        run.check()?;
        let radius = magnitude(&weight)?.multiply_by_power_of_two(1)?;
        if radius <= epsilon {
            let tail = if k == 0 {
                sum
            } else {
                let (sin, cos) = sine_cosine(&phase, w, run)?;
                product(
                    &Complex {
                        real: cos,
                        imaginary: sin,
                    },
                    &sum,
                    w,
                    run,
                )?
            };
            let value = match primitive {
                Primitive::Sine => scale(&pi_ball(w, run)?, -1)?.subtract(&tail.imaginary, w)?,
                Primitive::Cosine => tail.real.negate(),
                Primitive::FresnelSine => {
                    exact(Dyadic::power_of_two(-1)).subtract(&tail.imaginary, w)?
                }
                Primitive::FresnelCosine => {
                    exact(Dyadic::power_of_two(-1)).subtract(&tail.real, w)?
                }
            };
            let value = widen(value, &radius)?;
            return Ok(Some(if reflect && matches!(primitive, Primitive::Cosine) {
                Complex {
                    real: value,
                    imaginary: pi_ball(w, run)?,
                }
            } else {
                Complex::real(if reflect { value.negate() } else { value })
            }));
        }
        let scale = inverse_scale.multiply(
            &exact(integer(if fresnel { 2 * k + 1 } else { k + 1 })),
            w,
            run,
        )?;
        if lower(&scale)? >= Dyadic::ONE {
            // All later weight ratios are larger, so the bound cannot improve.
            break;
        }
        match k % 4 {
            0 => sum.imaginary = sum.imaginary.add(&weight, w)?,
            1 => sum.real = sum.real.add(&weight, w)?,
            2 => sum.imaginary = sum.imaginary.subtract(&weight, w)?,
            _ => sum.real = sum.real.subtract(&weight, w)?,
        }
        weight = weight.multiply(&scale, w, run)?;
    }
    Ok(None)
}
