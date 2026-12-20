//! An exact derivative may specialize to a derivative plus c*Dlog(a)
//! at primitive infinity. Track that logarithmic term through exponential
//! and primitive levels without adjoining a fractional power of its argument.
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

pub(super) enum PrimitiveInfinity {
    Gauge { homogeneous: F, leading: F },
    Injective(Option<(F, Rational)>),
    Limit,
}

/// Separate the constant term at primitive infinity into an exact rate
/// and logarithmic rates. The incoming shift specializes to the log of
/// its leading coefficient. The exact part can contribute another shift
/// through the linear term of its primitive. Keep both as a single log
/// of a rational product with integer powers and one common scale.
pub(super) fn primitive_infinity(
    level: &Lower<'_, '_>,
    rate: &F,
    log: &LogRate<'_>,
) -> Result<PrimitiveInfinity, Error> {
    let k = &level.qx;
    let previous = level.previous.as_deref();
    let leading = coefficient(level, log, true)?;
    let derivative = match previous {
        Some(previous) => previous.derive(k, &leading)?,
        None => base::derive(k, &leading)?,
    };
    let log_part = k.multiply(&k.rational(&log.scale), &k.divide(&derivative, &leading)?)?;
    let rest = k.subtract(rate, &log_part)?;
    let c = if k.is_zero(&rest) {
        k.zero()
    } else {
        match previous {
            Some(previous) => match previous.limited(k, &level.h, &rest)? {
                Decision::Elementary((_, c)) => c,
                _ => return Ok(PrimitiveInfinity::Limit),
            },
            None => match base::limited(k, &level.h, &rest)? {
                Some((_, c)) => c,
                None => return Ok(PrimitiveInfinity::Limit),
            },
        }
    };
    let exact = k.subtract(&rest, &k.multiply(&c, &level.h)?)?;
    let Some(c) = k.as_rational(&c) else {
        k.check()?;
        return Ok(PrimitiveInfinity::Limit);
    };
    let q = &RationalField { ctx: k.ctx };
    let combined = if c.is_zero() {
        Some((leading.clone(), log.scale.clone()))
    } else if k.is_constant(&leading) {
        Some((level.argument.clone(), c))
    } else {
        let powers = [log.scale.clone(), c];
        let Some(denominator) = log_derivative::common_denominator(&powers) else {
            return Ok(PrimitiveInfinity::Limit);
        };
        let d = q.integer(denominator)?;
        let powers = [q.multiply(&powers[0], &d)?, q.multiply(&powers[1], &d)?];
        let Product::Value(argument) = log_derivative::rational_product(
            k,
            [leading.clone(), level.argument.clone()],
            &powers,
        )?
        else {
            return Ok(PrimitiveInfinity::Limit);
        };
        Some((argument, q.inverse(&d)?))
    }
    .filter(|(arg, _)| !k.is_constant(arg));
    let inverse = match (&combined, previous) {
        (Some((argument, scale)), Some(previous)) => log_derivative::shifted_product(
            previous,
            k,
            &exact,
            &LogRate {
                argument,
                scale: scale.clone(),
            },
        )?,
        (Some((argument, scale)), None) if k.is_zero(&exact) => {
            log_derivative::rational_product(k, [argument.clone()], &[scale.negate()])?
        }
        (None, Some(previous)) => log_derivative::exact_product(previous, k, &k.negate(&exact)?)?,
        // A nonzero rational exact derivative cannot equal a logarithmic
        // derivative at the base. In the absence of any rate, 1 is a gauge.
        (None, None) if k.is_zero(&exact) => Product::Value(k.one()),
        _ => Product::Irrational,
    };
    Ok(match inverse {
        Product::Value(homogeneous) => PrimitiveInfinity::Gauge {
            homogeneous,
            leading,
        },
        Product::Irrational => PrimitiveInfinity::Injective(combined),
        Product::Limit => PrimitiveInfinity::Limit,
    })
}

/// After subtracting the degree-zero rate at primitive infinity,
/// Dlog(a) contributes deg(a)*Ds/s plus an exact derivative at order 1/s.
/// A polynomial numerator can therefore have an extra leading mode at
/// deg(bound) - c*deg(a). Fractional or negative degrees cannot occur.
pub(super) fn primitive_limit(
    level: &Lower<'_, '_>,
    log: &LogRate<'_>,
    denominator_degree: usize,
    limit: usize,
) -> Result<Option<usize>, Error> {
    let q = &RationalField { ctx: level.qx.ctx };
    let (a, d) = level.parts(log.argument)?;
    let degree = q.integer(a.degree_or_zero() as i64 - d.degree_or_zero() as i64)?;
    let shifted = q.subtract(
        &q.integer(denominator_degree as i64)?,
        &q.multiply(&log.scale, &degree)?,
    )?;
    if !shifted.is_integer() || shifted.signum() < 0 {
        return Ok(Some(limit));
    }
    Ok(shifted
        .numerator()
        .to_i64()
        .and_then(|n| usize::try_from(n).ok())
        .filter(|&n| n <= limit.max(128))
        .map(|n| limit.max(n)))
}

pub(super) fn resonance(
    level: &Lower<'_, '_>,
    rate: &F,
    sign: i64,
    log: Option<&LogRate<'_>>,
    limit: usize,
) -> Result<Resonance, Error> {
    let Some(log) = log else {
        return log_derivative::resonance(level, rate, sign, sign > 0, limit);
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
        limit,
    )
}
