//! Certify the two real inverses of w*exp(w) by monotone bracketing.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::{
    balls::exact,
    exponential::exponential,
    gamma::{binary, small_integer},
    intervals::{hull, is_exactly, is_real, lower, upper},
};

fn forward(w: &Dyadic, precision: u64, run: &Run) -> Result<Ball, Error> {
    let p = exact(w.clone());
    Ok(p.multiply(&exponential(&p, precision, run)?, precision, run)?)
}

fn certify(x: &Ball, down: bool, bits: u64, run: &Run) -> Result<Ball, Error> {
    if is_exactly(x, 0) && !down {
        return Ok(x.clone());
    }
    let w = bits + 36;
    let lower_x = lower(x)?;
    let upper_x = upper(x)?;
    let minus_one = Dyadic::ONE.negate();
    if lower_x <= upper(&forward(&minus_one, w, run)?)? || (down && upper_x >= Dyadic::ZERO) {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let (mut lo, mut hi) = if down {
        let mut lo = minus_one.clone();
        for _ in 0..20 {
            if lower(&forward(&lo, w, run)?)? >= upper_x {
                break;
            }
            run.check()?;
            lo = lo.multiply_by_power_of_two(1)?;
        }
        if lower(&forward(&lo, w, run)?)? < upper_x {
            return Err(ArithmeticError::NotDetermined.into());
        }
        (lo, minus_one)
    } else {
        let mut hi = Dyadic::ONE;
        for _ in 0..20 {
            if lower(&forward(&hi, w, run)?)? >= upper_x {
                break;
            }
            run.check()?;
            hi = hi.multiply_by_power_of_two(1)?;
        }
        if lower(&forward(&hi, w, run)?)? < upper_x {
            return Err(ArithmeticError::NotDetermined.into());
        }
        (minus_one, hi)
    };
    let target = Dyadic::power_of_two(-(bits as i64) - 8);
    for _ in 0..(3 * bits + 64) {
        run.check()?;
        let size = hi.subtract(&lo)?;
        if size <= target {
            return Ok(hull(&exact(lo), &exact(hi))?);
        }
        let quarter = size.multiply_by_power_of_two(-2)?;
        let midpoint = lo.add(&quarter.multiply_by_power_of_two(1)?)?;
        let mut changed = false;
        for p in [
            midpoint.clone(),
            midpoint.subtract(&quarter)?,
            midpoint.add(&quarter)?,
        ] {
            let q = forward(&p, w, run)?;
            if upper(&q)? <= lower_x {
                if down {
                    hi = p
                } else {
                    lo = p
                };
                changed = true;
                break;
            }
            if lower(&q)? >= upper_x {
                if down {
                    lo = p
                } else {
                    hi = p
                };
                changed = true;
                break;
            }
        }
        if !changed {
            // The input rectangle or rounding may be wider than the target.
            // The outer numeric engine checks the returned enclosure's precision.
            return Ok(hull(&exact(lo), &exact(hi))?);
        }
    }
    Err(ArithmeticError::NotDetermined.into())
}

pub(crate) fn lambert_w(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, |z, k, bits, run| {
        let Some(branch @ (-1 | 0)) = small_integer(k) else {
            return Err(ArithmeticError::NotDetermined.into());
        };
        if bits > 448 || !is_real(z) {
            return Err(ArithmeticError::NotDetermined.into());
        }
        Ok(super::complex::Complex::real(certify(
            &z.real,
            branch == -1,
            bits,
            run,
        )?))
    })
}
