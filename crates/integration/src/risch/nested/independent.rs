//! Towers whose arguments lie in Q(x). Independence of the rates within
//! each family is tested over the constants, not over the coefficient field.
use super::*;
use crate::field::RationalField;
use verin_kernel::Rational;

type Q = Polynomial<Rational>;

fn in_span(k: &K<'_, '_>, known: &[F], test: &F) -> Result<bool, Error> {
    if known.is_empty() {
        return Ok(k.is_zero(test));
    }
    let q = &RationalField { ctx: k.ctx };
    let parts = known
        .iter()
        .chain([test])
        .map(|f| base::parts(q, f))
        .collect::<Result<Vec<_>, _>>()?;
    let mut denominator = Q::constant(q, q.one());
    for (_, d) in &parts {
        denominator = p::multiply(q, &denominator, d)?;
    }
    let mut pivots = std::collections::BTreeMap::<usize, Q>::new();
    for (i, (a, d)) in parts.into_iter().enumerate() {
        let mut r = p::multiply(q, &a, &p::divide_with_remainder(q, &denominator, &d)?.0)?;
        while let Some(n) = r.degree() {
            let Some(v) = pivots.get(&n) else {
                break;
            };
            let c = q.divide(&r.leading_coefficient(q), &v.leading_coefficient(q))?;
            r = p::subtract(q, &r, &p::scale(q, v, &c)?)?;
        }
        if i == known.len() {
            return Ok(r.is_zero());
        }
        if let Some(n) = r.degree() {
            pivots.insert(n, r);
        }
    }
    unreachable!()
}

/// No new constants: at a primitive level a logarithmic derivative in
/// the base must already be one in the preceding field. At an exponential
/// level, descend after subtracting an integer multiple of its rate.
/// At Q(x), a rational derivative cannot be a nonzero logarithmic
/// derivative. In the logarithmic family, a derivative in Q(x) can only
/// acquire a rational primitive from a constant linear combination of the
/// earlier logarithms plus a rational primitive in Q(x); compare residues.
pub(super) fn admit<'c, 'w>(
    b: &Builder<'c, 'w>,
    heads: &[(Expr, Expr, bool)],
) -> Result<Option<Lower<'c, 'w>>, Error> {
    if heads.is_empty() || heads.len() > 16 {
        return Ok(None);
    }
    let qx = K::new(b.ctx, 1);
    let mut rates = [vec![], vec![]];
    let mut level: Option<Lower<'c, 'w>> = None;
    for &(t, argument, exp) in heads
        .iter()
        .filter(|h| h.2)
        .chain(heads.iter().filter(|h| !h.2))
    {
        let Some(value) = tower::read(&qx, b.variable, t, t, argument)? else {
            return Ok(None);
        };
        let rate = if exp {
            value.du
        } else {
            qx.divide(&value.du, &value.u)?
        };
        let known = &mut rates[usize::from(exp)];
        if in_span(&qx, known, &rate)? {
            return Ok(None);
        }
        let (parameters, k, h, argument) = match &level {
            Some(lower) => {
                let parameters = lower.full_parameters();
                let k = K::new(b.ctx, parameters.len());
                let h = lift(lower, &k, &rate)?;
                let argument = lift(lower, &k, &value.u)?;
                (parameters, k, h, argument)
            }
            None => (vec![b.variable], K::new(b.ctx, 1), rate.clone(), value.u),
        };
        known.push(rate);
        let axis = parameters.partition_point(|a| b.ctx.compare(*a, t).is_lt());
        level = Some(Lower {
            qx: k,
            axis,
            t,
            parameters,
            h,
            argument,
            exp,
            previous: level.map(Box::new),
        });
    }
    Ok(level)
}

fn lift(level: &Lower<'_, '_>, upper: &K<'_, '_>, f: &F) -> Result<F, Error> {
    let f = match &level.previous {
        Some(lower) => lift(lower, &level.qx, f)?,
        None => f.clone(),
    };
    level.promote(upper, &f)
}

impl Lower<'_, '_> {
    fn drop_base(&self, f: &F) -> Result<Option<F>, Error> {
        let (a, d) = self.parts(f)?;
        if a.degree_or_zero() != 0 || d.degree_or_zero() != 0 {
            return Ok(None);
        }
        let f = self
            .qx
            .divide(&a.coefficient(&self.qx, 0), &d.coefficient(&self.qx, 0))?;
        match &self.previous {
            Some(lower) => lower.drop_base(&f),
            None => Ok(Some(f)),
        }
    }
}

/// If h is a rational derivative from Q(x) independent of the lower
/// exponential rates, none of the leading equations can resonate. This
/// can also solve an RDE over a tower with rational-argument logarithms.
pub(super) fn exponential(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    h: &F,
    f: &F,
) -> Result<Option<Result<F, usize>>, Error> {
    let Some(rate) = independent_rate(level, upper, h)? else {
        return Ok(None);
    };
    solve(level, upper, &rate, f)
}

fn independent_rate(level: &Lower<'_, '_>, upper: &K<'_, '_>, h: &F) -> Result<Option<F>, Error> {
    let Some(rate) = level.drop_base(h)? else {
        return Ok(None);
    };
    let qx = K::new(upper.ctx, 1);
    if base::primitive(&qx, &rate)?.is_none() {
        return Ok(None);
    }
    let mut rates = vec![];
    let mut member = level;
    while let Some(lower) = &member.previous {
        let Some(r) = lower.drop_base(&member.h)? else {
            return Ok(None);
        };
        if member.exp {
            rates.push(r);
        }
        member = lower;
    }
    if member.exp {
        rates.push(member.h.clone());
    }
    if in_span(&qx, &rates, &rate)? {
        return Ok(None);
    }
    Ok(Some(rate))
}

fn solve(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    rate: &F,
    f: &F,
) -> Result<Option<Result<F, usize>>, Error> {
    let k = &level.qx;
    let (a, d) = level.parts(f)?;
    let n = d.degree_or_zero();
    let lc = d.leading_coefficient(k);
    let h = match &level.previous {
        Some(lower) => lift(lower, k, rate)?,
        None => rate.clone(),
    };
    let m = p::subtract(k, &p::scale(k, &d, &h)?, &level.derive_polynomial(&d)?)?;
    let mut r = p::multiply(k, &a, &d)?;
    let mut y = P::zero();
    // Only normal poles occur except at a lower exponential's t=0.
    // A pole there or an extra infinity mode would require a logarithmic
    // derivative equal to the rate shifted by an integer multiple of Dt/t,
    // ruled out by the same independence test. Thus d clears y and the
    // image of Y=d*y cannot have degree below n+deg(Y).
    while let Some(j) = r.degree().and_then(|i| i.checked_sub(n)) {
        k.check()?;
        let shifted = if level.exp {
            k.add(&h, &k.multiply(&level.h, &k.integer(j as i64 - n as i64)?)?)?
        } else {
            h.clone()
        };
        let rhs = k.divide(&r.leading_coefficient(k), &k.multiply(&lc, &lc)?)?;
        let result = match &level.previous {
            Some(lower) => {
                let Some(shifted) = lower.drop_base(&shifted)? else {
                    return Ok(None);
                };
                solve(lower, k, &shifted, &rhs)?
            }
            None => base::exponential(k, &shifted, &rhs)?,
        };
        let value = match result {
            Some(Ok(v)) => v,
            other => return Ok(other),
        };
        let q = P::monomial(k, k.multiply(&lc, &value)?, j);
        let image = p::add(
            k,
            &p::multiply(k, &m, &q)?,
            &p::multiply(k, &d, &level.derive_polynomial(&q)?)?,
        )?;
        r = p::subtract(k, &r, &image)?;
        y = p::add(k, &y, &q)?;
    }
    if let Some(n) = r.degree() {
        return Ok(Some(Err(n)));
    }
    Ok(Some(Ok(
        upper.divide(&level.at(upper, &y)?, &level.at(upper, &d)?)?
    )))
}

/// Affine RDE with a base rate independent of all lower exponential
/// rates. Use a common denominator for the image and compose the exact
/// coefficient constraints in descending degree. The independence
/// proof for `solve` also excludes a homogeneous mode for every column.
pub(super) fn affine(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    h: &F,
    f: &[F],
) -> Result<Option<Result<bounded::Affine, usize>>, Error> {
    let Some(rate) = independent_rate(level, upper, h)? else {
        return Ok(None);
    };
    affine_solve(level, upper, &rate, f)
}

fn affine_solve(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    rate: &F,
    f: &[F],
) -> Result<Option<Result<bounded::Affine, usize>>, Error> {
    use bounded::{constrain, coordinates, reparameterize};
    let k = &level.qx;
    let parts = f
        .iter()
        .map(|f| level.parts(f))
        .collect::<Result<Vec<_>, _>>()?;
    let mut d = P::constant(k, k.one());
    for (_, divisor) in &parts {
        let common = p::gcd(k, &d, divisor)?;
        d = p::multiply(k, &d, &p::divide_with_remainder(k, divisor, &common)?.0)?;
    }
    let n = d.degree_or_zero();
    let lc = d.leading_coefficient(k);
    let h = match &level.previous {
        Some(lower) => lift(lower, k, rate)?,
        None => rate.clone(),
    };
    let m = p::subtract(k, &p::scale(k, &d, &h)?, &level.derive_polynomial(&d)?)?;
    let square = p::multiply(k, &d, &d)?;
    let mut residuals = parts
        .iter()
        .map(|(a, d0)| p::multiply(k, a, &p::divide_with_remainder(k, &square, d0)?.0))
        .collect::<Result<Vec<_>, _>>()?;
    let mut values = vec![P::zero(); f.len()];
    let mut map = coordinates(k, f.len() - 1);
    let lc2 = k.multiply(&lc, &lc)?;
    while let Some(degree) = residuals.iter().filter_map(Polynomial::degree).max() {
        k.check()?;
        if let Some(j) = degree.checked_sub(n) {
            let shifted = if level.exp {
                k.add(&h, &k.multiply(&level.h, &k.integer(j as i64 - n as i64)?)?)?
            } else {
                h.clone()
            };
            let rhs = residuals
                .iter()
                .map(|r| k.divide(&r.coefficient(k, degree), &lc2))
                .collect::<Result<Vec<_>, _>>()?;
            let (next, modes) = if let Some(lower) = &level.previous {
                let Some(shifted) = lower.drop_base(&shifted)? else {
                    return Ok(None);
                };
                match affine_solve(lower, k, &shifted, &rhs)? {
                    Some(Ok(solved)) => solved,
                    Some(Err(_)) => return Ok(Some(Err(j))),
                    None => return Ok(None),
                }
            } else {
                let Some(columns) = base::exponential_columns(k, &shifted, &rhs)? else {
                    return Ok(None);
                };
                let (mut modes, remainder): (Vec<_>, Vec<_>) = columns
                    .into_iter()
                    .map(|(v, r)| (P::constant(k, v), r))
                    .unzip();
                let mut next = coordinates(k, rhs.len() - 1);
                if !constrain(k, remainder, [&mut next, &mut modes])? {
                    return Ok(Some(Err(j)));
                }
                (next, modes)
            };
            map = reparameterize(k, &map, &next)?;
            residuals = reparameterize(k, &residuals, &next)?;
            values = reparameterize(k, &values, &next)?;
            for ((r, y), mode) in residuals.iter_mut().zip(&mut values).zip(modes) {
                let term = P::monomial(k, k.multiply(&lc, &mode.coefficient(k, 0))?, j);
                let image = p::add(
                    k,
                    &p::multiply(k, &m, &term)?,
                    &p::multiply(k, &d, &level.derive_polynomial(&term)?)?,
                )?;
                *r = p::subtract(k, r, &image)?;
                *y = p::add(k, y, &term)?;
            }
            if residuals
                .iter()
                .any(|r| r.degree().is_some_and(|n| n >= degree))
            {
                return Ok(None);
            }
        } else {
            let remainder = residuals.iter().map(|r| r.coefficient(k, degree)).collect();
            if !constrain(k, remainder, [&mut map, &mut values, &mut residuals])? {
                return Ok(Some(Err(degree)));
            }
        }
    }
    let map = map
        .iter()
        .map(|column| p::map(k, upper, column, |c| level.promote(upper, c)))
        .collect::<Result<Vec<_>, _>>()?;
    let d = level.at(upper, &d)?;
    let values = values
        .iter()
        .map(|y| Ok(P::constant(upper, upper.divide(&level.at(upper, y)?, &d)?)))
        .collect::<Result<Vec<_>, Error>>()?;
    Ok(Some(Ok((map, values))))
}
