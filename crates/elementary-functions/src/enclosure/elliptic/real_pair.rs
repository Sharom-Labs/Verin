//! Linear-time coefficients for the two real factors of an incomplete integral.

use verin_arithmetic::{ArithmeticError, Ball};

use super::{Complex, Dyadic, Error, Factor, Run, exact, integer, scale};
use crate::enclosure::balls::{top, widen};

pub(super) fn enclose(
    factors: &[Factor],
    sine: &Ball,
    q: Dyadic,
    bits: u64,
    w: u64,
    run: &Run,
) -> Result<Complex, Error> {
    let [left, right] = factors else {
        unreachable!("an incomplete first- or second-kind moment has two factors");
    };
    if q.is_zero() {
        return Ok(Complex::real(sine.clone()));
    }
    // P G' = ((h*b+c)/2 - (h+1)*b*c*t/2) G for
    // G=(1-b*t)^(-h/2)(1-c*t)^(-1/2) and P=(1-b*t)(1-c*t).
    let b = &left.base.real;
    let c = &right.base.real;
    let h = left.half_exponent;
    let slope = b.add(c, w)?;
    let mut linear = scale(
        &if h == 1 {
            slope.clone()
        } else {
            c.subtract(b, w)?
        },
        -1,
    )?;
    let quadratic = b.multiply(c, w, run)?;
    let one = exact(Dyadic::ONE);
    let mut sum = one.clone();
    let mut previous = one;
    let mut older = exact(Dyadic::ZERO);
    let q_log = top(&q).min(-1);
    let tolerance = Dyadic::power_of_two(-(bits as i64) - 8);
    for j in 1..=384_i64 {
        run.check()?;
        // The total degree-j coefficient is bounded by (j+1)q^j;
        // the moment and sine have modulus <=1. For j>=1 and q<=1/2,
        // the majorant ratio is at most 3/4. Use q <= 2^q_log.
        let radius = integer(j + 1).multiply_by_power_of_two(2 + j * q_log)?;
        if radius <= tolerance {
            return Ok(Complex::real(widen(sum.multiply(sine, w, run)?, &radius)?));
        }
        let front = linear.multiply(&previous, w, run)?;
        let c_j = if j == 1 {
            front
        } else {
            let k = j - 2 + (h + 1) / 2;
            let back = quadratic
                .multiply(&older, w, run)?
                .multiply(&exact(integer(k)), w, run)?;
            front
                .subtract(&back, w)?
                .divide(&exact(integer(j)), w, run)?
        };
        sum = sum.add(&c_j.divide(&exact(integer(2 * j + 1)), w, run)?, w)?;
        older = previous;
        previous = c_j;
        linear = linear.add(&slope, w)?;
    }
    Err(ArithmeticError::NotDetermined.into())
}
