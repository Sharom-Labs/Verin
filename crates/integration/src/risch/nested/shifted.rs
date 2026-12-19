//! An exact derivative may specialize to a derivative plus c*Dlog(a)
//! at primitive infinity. Track that logarithmic term through exponential
//! levels without adjoining a fractional power of its argument.
use super::*;
use crate::field::RationalField;
use log_derivative::Resonance;
use verin_kernel::Rational;

pub(super) struct LogRate<'a> {
    pub(super) argument: &'a F,
    pub(super) scale: Rational,
}

/// A normal prime of a can permit an extra pole of y only when
/// c*ord_p(a) is a positive integer. A pole of the exact derivative
/// has order at least two and can only make this bound excessive.
pub(super) fn normal_bound(
    level: &Lower<'_, '_>,
    log: &LogRate<'_>,
    mut bound: P,
) -> Result<Option<P>, Error> {
    let k = &level.qx;
    let q = &RationalField { ctx: k.ctx };
    let (a, d) = level.parts(log.argument)?;
    for (poly, sign) in [(a, 1), (d, -1)] {
        for (j, factor) in p::square_free(k, &poly)?.into_iter().enumerate() {
            if factor.degree_or_zero() == 0 {
                continue;
            }
            let n = q.multiply(&log.scale, &q.integer(sign * (j as i64 + 1))?)?;
            if n.signum() <= 0 || !n.is_integer() {
                continue;
            }
            let Some(n) = n.numerator().to_i64().filter(|&n| n <= 128) else {
                return Ok(None);
            };
            let power = p::power(k, &factor, n as u32)?;
            let shared = p::gcd(k, &bound, &power)?;
            bound = p::multiply(k, &bound, &p::divide_with_remainder(k, &power, &shared)?.0)?;
        }
    }
    Ok(Some(bound))
}

/// Leading coefficient of the logarithmic argument. Its pure monomial
/// factor contributes only a multiple of the current exact rate.
pub(super) fn coefficient(
    level: &Lower<'_, '_>,
    log: &LogRate<'_>,
    at_infinity: bool,
) -> Result<F, Error> {
    let k = &level.qx;
    let (a, d) = level.parts(log.argument)?;
    let at = |poly: &P| {
        if at_infinity {
            poly.leading_coefficient(k)
        } else {
            poly.coefficients()
                .iter()
                .find(|c| !k.is_zero(c))
                .expect("nonzero logarithm argument polynomial")
                .clone()
        }
    };
    k.divide(&at(&a), &at(&d))
}

pub(super) fn resonance(
    level: &Lower<'_, '_>,
    rate: &F,
    sign: i64,
    log: Option<&LogRate<'_>>,
) -> Result<Resonance, Error> {
    let Some(log) = log else {
        return log_derivative::resonance(level, rate, sign, sign > 0);
    };
    let k = &level.qx;
    let coefficient = coefficient(level, log, sign > 0)?;
    let derivative = match &level.previous {
        Some(lower) => lower.derive(k, &coefficient)?,
        None => base::derive(k, &coefficient)?,
    };
    let log_part = k.multiply(
        &k.rational(&log.scale),
        &k.divide(&derivative, &coefficient)?,
    )?;
    let exact = k.subtract(rate, &log_part)?;
    log_derivative::resonance_with_factor(
        level,
        &exact,
        sign,
        true,
        Some(&LogRate {
            argument: &coefficient,
            scale: log.scale.clone(),
        }),
    )
}
