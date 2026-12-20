//! Independent enclosure data for nonsingular rational logarithms.
//! Invert the tail coordinate, separate its logarithmic endpoint,
//! and enclose the Taylor remainder there without using any residue.
use super::*;
use verin_polynomials::RationalPolynomial;

#[doc(hidden)]
pub struct NumericLogRay {
    pub body: Expr,
    pub cutoff: Rational,
    pub regular_tail: Expr,
    pub correction: Expr,
    pub error: Rational,
}

pub(in crate::definite) fn rays(
    ctx: &Ctx<'_>,
    body: Expr,
    lower: Option<&Rational>,
    upper: Option<&Rational>,
    bits: u64,
) -> Result<Option<Vec<NumericLogRay>>, Error> {
    if bits > 512 {
        return Ok(None);
    }
    let variable = ctx.slot(0)?;
    let b = &Builder {
        ctx,
        variable,
        parameters: vec![],
        real: true,
    };
    let (
        Weight::Log {
            absolute,
            power: 1,
            argument,
        },
        rational,
    ) = peel(b, body)?
    else {
        return Ok(None);
    };
    let k = &RationalField { ctx };
    let (Some((a, d)), Some((u, v))) = (read(k, variable, rational)?, read(k, variable, argument)?)
    else {
        return Ok(None);
    };
    if a.is_zero()
        || u.is_zero()
        || d.degree_or_zero() <= a.degree_or_zero()
        || d.degree_or_zero() == a.degree_or_zero() + 1
            && !unit_log_at_infinity(k, &u, &v, absolute)
        || d.degree_or_zero() > 24
        || u.degree_or_zero() + v.degree_or_zero() > 12
    {
        return Ok(None);
    }
    let zero = k.zero();
    let charts = match (lower, upper) {
        (None, None) => vec![(&zero, -1), (&zero, 1)],
        (Some(a), None) => vec![(a, 1)],
        (None, Some(b)) => vec![(b, -1)],
        _ => return Ok(None),
    };
    let mut out = Vec::with_capacity(charts.len());
    for (origin, direction) in charts {
        let (a, d) = chart(k, [&a, &d], origin, direction)?;
        let (u, v) = chart(k, [&u, &v], origin, direction)?;
        let Some(ray) = ray(b, k, [&a, &d, &u, &v], absolute, bits)? else {
            return Ok(None);
        };
        out.push(ray);
    }
    Ok(Some(out))
}

fn ray(
    b: &Builder<'_, '_>,
    k: &RationalField<'_, '_>,
    [a, d, u, v]: [&Q; 4],
    absolute: bool,
    bits: u64,
) -> Result<Option<NumericLogRay>, Error> {
    for poly in [d, u, v] {
        let (_, integer) = RationalPolynomial::new(poly.coefficients().to_vec())
            .content_and_primitive_part(k.ctx.run())
            .map_err(crate::polynomial_error)?;
        if integer
            .real_root_count(Some(&Rational::ZERO), None, k.ctx.run())
            .map_err(crate::polynomial_error)?
            != Some(0)
        {
            return Ok(None);
        }
    }
    let scale = k.divide(&u.leading_coefficient(k), &v.leading_coefficient(k))?;
    if scale.signum() < 0 && !absolute {
        return Ok(None);
    }
    let two = k.integer(2)?;
    let bound = |p: &Q| -> Result<Rational, Error> {
        let degree = p.degree_or_zero();
        let norm = p.coefficients()[..degree]
            .iter()
            .try_fold(k.zero(), |sum, q| k.add(&sum, &q.abs()))?;
        k.divide(
            &k.multiply(&k.integer(4)?, &norm)?,
            &p.leading_coefficient(k).abs(),
        )
    };
    let minimum = two.clone().max(bound(d)?).max(bound(u)?).max(bound(v)?);
    let mut cutoff = two.clone();
    let mut exponent = 1_i64;
    while cutoff < minimum {
        k.check()?;
        cutoff = k.multiply(&cutoff, &two)?;
        exponent += 1;
        if exponent > 48 {
            return Ok(None);
        }
    }
    let delta = k.inverse(&cutoff)?;
    let inverted = |p: &Q| -> Result<Q, Error> {
        let mut scale = k.one();
        let mut values = Vec::new();
        for c in p.coefficients().iter().rev() {
            values.push(k.multiply(c, &scale)?);
            scale = k.multiply(&scale, &delta)?;
        }
        Ok(Q::new(k, values))
    };
    let polynomial = |p: &Q| build::polynomial(k, b, p, b.variable);
    let positive_ratio = |u: &Q, v: &Q| {
        let ratio = b.divide(polynomial(u)?, polynomial(v)?)?;
        if scale.signum() < 0 {
            b.multiply(&[b.integer(-1)?, ratio])
        } else {
            Ok(ratio)
        }
    };
    let body = b.multiply(&[
        b.divide(polynomial(a)?, polynomial(d)?)?,
        b.logarithm(positive_ratio(u, v)?, false)?,
    ])?;
    let (aa, dd) = (inverted(a)?, inverted(d)?);
    let gap = d.degree_or_zero() - a.degree_or_zero();
    if gap == 1 {
        let (correction, error) = unit_tail(b, k, [&aa, &dd, &inverted(u)?, &inverted(v)?], bits)?;
        return Ok(Some(NumericLogRay {
            body,
            cutoff,
            regular_tail: b.integer(0)?,
            correction,
            error,
        }));
    }
    let mut jacobian_scale = k.one();
    for _ in 1..gap {
        jacobian_scale = k.multiply(&jacobian_scale, &delta)?;
    }
    let regular_tail = b.multiply(&[
        b.rational(&jacobian_scale)?,
        b.ctx.power(b.variable, b.integer(gap as i64 - 2)?)?,
        b.divide(polynomial(&aa)?, polynomial(&dd)?)?,
        b.logarithm(positive_ratio(&inverted(u)?, &inverted(v)?)?, false)?,
    ])?;
    let log_degree = v.degree_or_zero() as i64 - u.degree_or_zero() as i64;
    let (correction, error) = if log_degree == 0 {
        (b.integer(0)?, k.zero())
    } else {
        log_moment(
            b,
            k,
            (&aa, &dd, a),
            (gap, log_degree),
            (&delta, &jacobian_scale, exponent),
            bits,
        )?
    };
    Ok(Some(NumericLogRay {
        body,
        cutoff,
        regular_tail,
        correction,
        error,
    }))
}

// With a unit limiting argument and degree gap one, inversion gives
// A(s)/D(s) * log(U(s)/V(s)) / s (with positive sign inside log).
// Its numerator vanishes at zero. On |s|=2, each reverse denominator
// or log polynomial differs from its constant by <= half its modulus.
// The normalized log has absolute value <= 2 log(2) < 2 on that circle.
fn unit_tail(
    b: &Builder<'_, '_>,
    k: &RationalField<'_, '_>,
    [a, d, u, v]: [&Q; 4],
    bits: u64,
) -> Result<(Expr, Rational), Error> {
    let norm = a.coefficients().iter().rev().try_fold(k.zero(), |sum, c| {
        k.add(&k.multiply(&sum, &k.integer(2)?)?, &c.abs())
    })?;
    let mut bound = k.divide(
        &k.multiply(&k.integer(4)?, &norm)?,
        &d.coefficient(k, 0).abs(),
    )?;
    let target = Rational::from_integer(
        verin_kernel::Integer::from_i64(2).power(bits as u32 + 6, k.ctx.run())?,
    )
    .reciprocal()?;
    let q0 = |num: &Q, den: &Q, known: &[Rational]| -> Result<Rational, Error> {
        let n = known.len();
        let mut c = num.coefficient(k, n);
        for j in 1..=n.min(den.degree_or_zero()) {
            c = k.subtract(&c, &k.multiply(&known[n - j], &den.coefficient(k, j))?)?;
        }
        k.divide(&c, &den.coefficient(k, 0))
    };
    let du = p::derivative(k, u)?;
    let dv = p::derivative(k, v)?;
    let mut qs = Vec::new();
    let mut us = Vec::new();
    let mut vs = Vec::new();
    let mut logarithm = Vec::new();
    let mut area = k.zero();
    for n in 0..=768 {
        k.check()?;
        let order = k.integer((n + 1) as i64)?;
        let error = k.divide(&bound, &order)?;
        if error <= target {
            return Ok((b.rational(&area)?, error));
        }
        qs.push(q0(a, d, &qs)?);
        us.push(q0(&du, u, &us)?);
        vs.push(q0(&dv, v, &vs)?);
        logarithm.push(k.divide(&k.subtract(&us[n], &vs[n])?, &order)?);
        // Coefficient of s^(n+1) in (A/D) log(U/V). Division
        // by s and exact integration from 0 to 1 divides by n+1.
        let mut coefficient = k.zero();
        for j in 0..=n {
            coefficient = k.add(&coefficient, &k.multiply(&qs[j], &logarithm[n - j])?)?;
        }
        area = k.add(&area, &k.divide(&coefficient, &order)?)?;
        bound = k.divide(&bound, &k.integer(2)?)?;
    }
    // Precision can exceed the configured series budget. The partial
    // sum still has a rigorous remainder; the caller can reject it.
    Ok((b.rational(&area)?, k.divide(&bound, &k.integer(770)?)?))
}

// On |s|=2, D_rev(delta*s) is at least half its leading (original)
// coefficient in magnitude. Cauchy's bound gives a geometric tail for
// the quotient. Integrate the omitted terms against s^(gap-2)*log(delta*s)
// using log(2)<1. The computed Taylor moments use log(delta) exactly.
fn log_moment(
    b: &Builder<'_, '_>,
    k: &RationalField<'_, '_>,
    (a, d, original_a): (&Q, &Q, &Q),
    (gap, degree): (usize, i64),
    (delta, scale, exponent): (&Rational, &Rational, i64),
    bits: u64,
) -> Result<(Expr, Rational), Error> {
    let norm = original_a
        .coefficients()
        .iter()
        .try_fold(k.zero(), |sum, q| k.add(&sum, &q.abs()))?;
    let twice_bound = k.divide(
        &k.multiply(&k.integer(4)?, &norm)?,
        &d.coefficient(k, 0).abs(),
    )?;
    let signed_scale = k.multiply(scale, &k.integer(degree)?)?;
    let two = k.integer(2)?;
    let mut bound = k.multiply(&twice_bound, &signed_scale.abs())?;
    let target = Rational::from_integer(
        verin_kernel::Integer::from_i64(2).power(bits as u32 + 6, k.ctx.run())?,
    )
    .reciprocal()?;
    let mut coefficients = Vec::new();
    let (mut logarithm, mut constant) = (k.zero(), k.zero());
    for n in 0..=640 {
        k.check()?;
        let moment = k.integer((n + gap - 1) as i64)?;
        let error = k.multiply(
            &bound,
            &k.divide(
                &k.add(&k.integer(exponent)?, &k.inverse(&moment)?)?,
                &moment,
            )?,
        )?;
        if error <= target {
            let log_delta = b.logarithm(b.rational(delta)?, false)?;
            let correction = b.multiply(&[
                b.rational(&signed_scale)?,
                b.add(&[
                    b.multiply(&[b.rational(&logarithm)?, log_delta])?,
                    b.rational(&constant)?,
                ])?,
            ])?;
            return Ok((correction, error));
        }
        let mut next = a.coefficient(k, n);
        for j in 1..=n.min(d.degree_or_zero()) {
            next = k.subtract(
                &next,
                &k.multiply(&d.coefficient(k, j), &coefficients[n - j])?,
            )?;
        }
        next = k.divide(&next, &d.coefficient(k, 0))?;
        let value = k.divide(&next, &moment)?;
        logarithm = k.add(&logarithm, &value)?;
        constant = k.subtract(&constant, &k.divide(&value, &moment)?)?;
        coefficients.push(next);
        bound = k.divide(&bound, &two)?;
    }
    // Every admitted case has small enough exponent and degrees for this
    // cap in practice. Treat exceeding it as a refused enclosure.
    Err(Error::new(
        verin_kernel::ErrorKind::PrecisionNotReached,
        "rational logarithm tail exceeded its Taylor limit",
    ))
}
