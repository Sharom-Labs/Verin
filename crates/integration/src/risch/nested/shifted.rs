//! An exact derivative may specialize to a derivative plus c*Dlog(a)
//! at primitive infinity. Over an exponential monomial over Q(x), track
//! that logarithmic term without adjoining a fractional power of a.
use super::*;
use crate::field::RationalField;
use log_derivative::{Product, Resonance};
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
    let (a, d) = level.parts(log.argument)?;
    let at = |poly: &P| {
        if sign > 0 {
            poly.leading_coefficient(k)
        } else {
            poly.coefficients()
                .iter()
                .find(|c| !k.is_zero(c))
                .expect("nonzero logarithm argument polynomial")
                .clone()
        }
    };
    let coefficient = k.divide(&at(&a), &at(&d))?;
    let log_part = k.divide(&base::derive(k, &coefficient)?, &coefficient)?;
    let log_part = k.multiply(&k.rational(&log.scale), &log_part)?;
    // The discarded t^m of a contributes c*m*eta, itself an exact
    // derivative over Q(x). The remaining exact derivative must cancel
    // j*eta since no nonzero rational derivative is a Dlog over Q(x).
    let exact = k.subtract(rate, &log_part)?;
    let ratio = k.divide(&exact, &level.h)?;
    if !k.is_constant(&ratio) {
        return Ok(Resonance::None);
    }
    let Some(ratio) = k.as_rational(&ratio) else {
        k.check()?;
        return Ok(Resonance::Limit);
    };
    let index = if sign > 0 { ratio.negate() } else { ratio };
    if !index.is_integer() || index.signum() < 0 {
        return Ok(Resonance::None);
    }
    let Some(index) = index.numerator().to_i64().filter(|&n| n <= 128) else {
        return Ok(Resonance::Limit);
    };
    Ok(
        match log_derivative::rational_product(k, [coefficient], &[log.scale.negate()])? {
            Product::Value(homogeneous) => Resonance::Mode {
                index: index as usize,
                homogeneous,
            },
            Product::Irrational => Resonance::None,
            Product::Limit => Resonance::Limit,
        },
    )
}
