//! Bounded RDE coefficients. The leading coefficient equations descend
//! in t-degree and recurse in the tower. Exponential resonance uses
//! logarithmic derivatives in the entire lower coefficient field.
//! At most one of them is resonant; its integration constant is kept until
//! the lower coefficients determine it or give an exact obstruction.
use super::*;

pub(super) struct Bounds<'a, 'b> {
    pub(super) denominator_degree: usize,
    pub(super) log: Option<&'a shifted::LogRate<'b>>,
    pub(super) lower_log: Option<&'a shifted::LogRate<'b>>,
}

pub(super) fn solve(
    lower: &Lower<'_, '_>,
    v: &P,
    m: &P,
    target: P,
    bounds: Bounds<'_, '_>,
) -> Result<Option<Result<P, usize>>, Error> {
    let Bounds {
        denominator_degree,
        log,
        lower_log,
    } = bounds;
    let k = &lower.qx;
    let shift = v.degree_or_zero();
    let lead = v.leading_coefficient(k);
    let at_infinity = k.divide(&m.coefficient(k, shift), &lead)?;
    let mut homogeneous = None;
    if lower.exp {
        // The next mode may be hidden by cancellation of its leading
        // coefficient. Allow one degree beyond the cleared input.
        let limit = denominator_degree.max(
            target
                .degree_or_zero()
                .saturating_add(1)
                .saturating_sub(shift),
        );
        match shifted::resonance(lower, &at_infinity, 1, log, limit)? {
            log_derivative::Resonance::None => {}
            log_derivative::Resonance::Limit => return Ok(None),
            log_derivative::Resonance::Mode {
                index,
                homogeneous: value,
            } => {
                homogeneous = Some((index, value));
            }
        }
    } else if k.is_zero(&at_infinity) {
        // For a primitive t and H=Du=O(1/t), the coefficient of 1/t in
        // H is an exact rational derivative. If y has degree N larger
        // than deg(f), its leading coefficient is constant. Its next
        // equation contains N*Dt, which cannot have a rational primitive
        // unless N=0; thus N <= max(0, deg(f)+1).
        let limit =
            denominator_degree.max(target.degree().map_or(0, |n| (n + 1).saturating_sub(shift)));
        let limit = match log {
            Some(log) => match shifted::primitive_limit(lower, log, denominator_degree, limit)? {
                Some(limit) => limit,
                None => return Ok(None),
            },
            None => limit,
        };
        return Ok(primitive_modes(lower, v, m, vec![target], limit)?
            .map(|value| value.map(|(_, mut values)| values.swap_remove(0))));
    }

    let mut r = [target, P::zero()];
    let mut b = [P::zero(), P::zero()];
    let mut free = false;
    let fix = |array: &mut [P; 2], c: &F| -> Result<(), Error> {
        array[0] = p::add(k, &array[0], &p::scale(k, &array[1], c)?)?;
        array[1] = P::zero();
        Ok(())
    };
    // A nonresonant zero leading coefficient gives a zero mode. Walk
    // the occupied degrees of either residual, but visit the homogeneous
    // pivot even if its right-hand side vanishes.
    while let Some(j) = r
        .iter()
        .filter_map(|p| p.degree()?.checked_sub(shift))
        .chain(homogeneous.as_ref().map(|(i, _)| *i))
        .max()
    {
        k.check()?;
        let resonance = if homogeneous.as_ref().is_some_and(|(i, _)| *i == j) {
            homogeneous.take()
        } else {
            None
        };
        let f0 = r[0].coefficient(k, shift + j);
        let f1 = r[1].coefficient(k, shift + j);
        let q = if lower.exp {
            k.add(&at_infinity, &k.multiply(&lower.h, &k.integer(j as i64)?)?)?
        } else {
            at_infinity.clone()
        };
        let f0 = k.divide(&f0, &lead)?;
        let f1 = k.divide(&f1, &lead)?;
        let cs = if let Some((_, g)) = resonance.as_ref() {
            let f0 = k.divide(&f0, g)?;
            // There is exactly one possible resonant degree because eta != 0.
            debug_assert!(!free);
            let value = match &lower.previous {
                Some(previous) => match previous.primitive(k, &f0)? {
                    Decision::Elementary(v) => v,
                    Decision::NonElementary(_) => return Ok(Some(Err(j))),
                    Decision::Unsupported => return Ok(None),
                },
                None => match base::primitive(k, &f0)? {
                    Some(v) => v,
                    None => return Ok(Some(Err(j))),
                },
            };
            free = true;
            [k.multiply(g, &value)?, g.clone()]
        } else if let Some(previous) = &lower.previous {
            let solve = |f: &F| {
                if k.is_zero(f) {
                    Ok(Some(Ok(k.zero())))
                } else {
                    previous.exponential_with_log(k, &q, f, lower_log)
                }
            };
            let a = solve(&f0)?;
            let b1 = solve(&f1)?;
            match (a, b1) {
                (Some(Ok(a)), Some(Ok(b1))) => [a, b1],
                (Some(Ok(a)), Some(Err(_))) => {
                    // A nonzero free constant would put an obstructed
                    // right-hand side outside the image.
                    fix(&mut b, &k.zero())?;
                    fix(&mut r, &k.zero())?;
                    free = false;
                    [a, k.zero()]
                }
                (Some(Err(n)), Some(Ok(_))) => return Ok(Some(Err(n))),
                // Two obstructed right-hand sides might cancel in
                // the quotient by the lower RDE image. Do not claim
                // non-elementarity without reducing that quotient.
                _ => return Ok(None),
            }
        } else if free {
            match base::exponential_affine(k, &q, [&f0, &f1])? {
                Some(Ok((mut cs, constraint))) => {
                    if let Some(c) = constraint {
                        fix(&mut b, &c)?;
                        fix(&mut r, &c)?;
                        cs[0] = k.add(&cs[0], &k.multiply(&c, &cs[1])?)?;
                        cs[1] = k.zero();
                        free = false;
                    }
                    cs
                }
                Some(Err(n)) => return Ok(Some(Err(n))),
                None => return Ok(None),
            }
        } else if k.is_zero(&f0) {
            [k.zero(), k.zero()]
        } else {
            match base::exponential(k, &q, &f0)? {
                Some(Ok(value)) => [value, k.zero()],
                Some(Err(n)) => return Ok(Some(Err(n))),
                None => return Ok(None),
            }
        };
        for (i, c) in cs.into_iter().enumerate() {
            if k.is_zero(&c) {
                continue;
            }
            let q = P::monomial(k, c, j);
            let image = p::add(
                k,
                &p::multiply(k, m, &q)?,
                &p::multiply(k, v, &lower.derive_polynomial(&q)?)?,
            )?;
            r[i] = p::subtract(k, &r[i], &image)?;
            b[i] = p::add(k, &b[i], &q)?;
        }
        if r.iter().any(|p| p.degree().is_some_and(|n| n >= shift + j)) {
            return Ok(None);
        }
    }
    if !r[1].is_zero() {
        let c = k.negate(&k.divide(&r[0].leading_coefficient(k), &r[1].leading_coefficient(k))?)?;
        if !k.is_constant(&c) {
            return Ok(Some(Err(r[0].degree_or_zero())));
        }
        fix(&mut r, &c)?;
        fix(&mut b, &c)?;
    }
    if let Some(n) = r[0].degree() {
        return Ok(Some(Err(n)));
    }
    let [value, _] = b;
    Ok(Some(Ok(value)))
}

/// An affine family, in the remaining free constants. The map expresses
/// the original parameters in those constants; the values are exact
/// primitives (or numerators for the cleared RDE).
pub(super) type Affine = (Vec<P>, Vec<P>);

pub(super) fn coordinates(k: &K<'_, '_>, n: usize) -> Vec<P> {
    std::iter::once(P::zero())
        .chain((0..n).map(|i| P::monomial(k, k.one(), i)))
        .collect()
}

/// Apply an affine parameter substitution simultaneously to every column.
pub(super) fn reparameterize(k: &K<'_, '_>, old: &[P], map: &[P]) -> Result<Vec<P>, Error> {
    map.iter()
        .enumerate()
        .map(|(j, image)| {
            let mut value = if j == 0 { old[0].clone() } else { P::zero() };
            for (i, column) in old[1..].iter().enumerate() {
                let c = image.coefficient(k, i);
                if !k.is_zero(&c) {
                    value = p::add(k, &value, &p::scale(k, column, &c)?)?;
                }
            }
            Ok(value)
        })
        .collect()
}

/// Under a primitive lower monomial with zero leading coefficient each
/// mode may introduce an integration constant. Keep the entire affine
/// space and intersect it with the residue equations at each tower level.
fn primitive_modes(
    lower: &Lower<'_, '_>,
    v: &P,
    m: &P,
    mut r: Vec<P>,
    limit: usize,
) -> Result<Option<Result<Affine, usize>>, Error> {
    let k = &lower.qx;
    let shift = v.degree_or_zero();
    let lead = v.leading_coefficient(k);
    let mut map = coordinates(k, r.len() - 1);
    let mut b = vec![P::zero(); r.len()];
    for j in (0..=limit).rev() {
        k.check()?;
        let mut values = Vec::with_capacity(r.len());
        let mut residues = Vec::with_capacity(r.len());
        for term in &r {
            let rhs = k.divide(&term.coefficient(k, shift + j), &lead)?;
            let (primitive, residue) = match &lower.previous {
                Some(previous) => previous.primitive_normal(k, &rhs)?,
                None => base::primitive_part(k, &rhs)?,
            };
            values.push(P::constant(k, primitive));
            residues.push(residue);
        }
        if !constrain(k, residues, [&mut b, &mut r, &mut values, &mut map])? {
            return Ok(Some(Err(j)));
        }
        if let Some(previous) = &lower.previous {
            let mut remaining = Vec::with_capacity(r.len());
            let mut solved = Vec::with_capacity(r.len());
            let mut uncertain = false;
            let mut impossible = false;
            for (i, (value, term)) in values.iter().zip(&r).enumerate() {
                let rhs = k.divide(&term.coefficient(k, shift + j), &lead)?;
                let g = value.coefficient(k, 0);
                let rest = k.subtract(&rhs, &previous.derive(k, &g)?)?;
                match previous.primitive(k, &rest)? {
                    Decision::Elementary(w) => solved.push(P::constant(k, k.add(&g, &w)?)),
                    Decision::NonElementary(_) if i == 0 => impossible = true,
                    _ => uncertain = true,
                }
                remaining.push(rest);
            }
            if uncertain {
                // Elements obstructed separately can cancel modulo
                // derivatives. Do not fix the constants independently.
                let Some(result) = affine_primitive(previous, k, &remaining)? else {
                    return Ok(None);
                };
                let Ok((next, exact)) = result else {
                    return Ok(Some(Err(j)));
                };
                b = reparameterize(k, &b, &next)?;
                r = reparameterize(k, &r, &next)?;
                map = reparameterize(k, &map, &next)?;
                values = reparameterize(k, &values, &next)?;
                for (value, w) in values.iter_mut().zip(exact) {
                    *value = p::add(k, value, &w)?;
                }
            } else if impossible {
                return Ok(Some(Err(j)));
            } else {
                values = solved;
            }
        }
        b.push(P::zero());
        r.push(P::zero());
        map.push(P::zero());
        values.push(P::constant(k, k.one()));
        for (i, c) in values.into_iter().enumerate() {
            let q = P::monomial(k, c.coefficient(k, 0), j);
            if q.is_zero() {
                continue;
            }
            let image = p::add(
                k,
                &p::multiply(k, m, &q)?,
                &p::multiply(k, v, &lower.derive_polynomial(&q)?)?,
            )?;
            r[i] = p::subtract(k, &r[i], &image)?;
            b[i] = p::add(k, &b[i], &q)?;
        }
    }
    while let Some(j) = r.iter().filter_map(|p| p.degree()).max() {
        let residual = r.iter().map(|p| p.coefficient(k, j)).collect();
        if !constrain(k, residual, [&mut b, &mut r, &mut map])? {
            return Ok(Some(Err(j)));
        }
    }
    Ok(Some(Ok((map, b))))
}

/// Recurse on a family known to have no normal residues at this level.
/// For a primitive monomial all remaining parts are polynomial. If the
/// largest input degree is n, a polynomial primitive has degree <= n+1:
/// a larger leading coefficient would be constant, and its next equation
/// would require a primitive of Dt in the lower field.
fn affine_primitive(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    rhs: &[F],
) -> Result<Option<Result<Affine, usize>>, Error> {
    if level.exp {
        return affine_laurent(level, upper, rhs);
    }
    let k = &level.qx;
    let mut polys = Vec::with_capacity(rhs.len());
    let mut limit = 0;
    for value in rhs {
        let (a, d) = level.parts(value)?;
        if d.degree_or_zero() != 0 {
            return Ok(None);
        }
        limit = limit.max(a.degree_or_zero().saturating_add(1));
        polys.push(p::scale(k, &a, &k.divide(&k.one(), &d.coefficient(k, 0))?)?);
    }
    let one = P::constant(k, k.one());
    let Some(result) = primitive_modes(level, &one, &P::zero(), polys, limit)? else {
        return Ok(None);
    };
    let (map, values) = match result {
        Ok(result) => result,
        Err(j) => return Ok(Some(Err(j))),
    };
    let map = map
        .iter()
        .map(|column| p::map(k, upper, column, |c| level.promote(upper, c)))
        .collect::<Result<Vec<_>, _>>()?;
    let values = values
        .iter()
        .map(|poly| Ok(P::constant(upper, level.at(upper, poly)?)))
        .collect::<Result<Vec<_>, Error>>()?;
    Ok(Some(Ok((map, values))))
}

/// Remove normal poles before passing the constrained family to the
/// logarithmic polynomial or exponential Laurent reduction.
fn primitive_family(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    rhs: &[F],
) -> Result<Option<Result<Affine, usize>>, Error> {
    let mut residuals = Vec::with_capacity(rhs.len());
    let mut exact = Vec::with_capacity(rhs.len());
    let mut remaining = Vec::with_capacity(rhs.len());
    for column in rhs {
        let (g, residue) = level.primitive_normal(upper, column)?;
        remaining.push(P::constant(
            upper,
            upper.subtract(column, &level.derive(upper, &g)?)?,
        ));
        residuals.push(residue);
        exact.push(P::constant(upper, g));
    }
    let mut map = coordinates(upper, rhs.len() - 1);
    if !constrain(upper, residuals, [&mut map, &mut exact, &mut remaining])? {
        return Ok(Some(Err(0)));
    }
    let remaining = remaining
        .iter()
        .map(|p| p.coefficient(upper, 0))
        .collect::<Vec<_>>();
    match affine_primitive(level, upper, &remaining)? {
        Some(Ok((next, values))) => {
            let exact = reparameterize(upper, &exact, &next)?;
            let values = values
                .iter()
                .zip(exact)
                .map(|(f, g)| p::add(upper, f, &g))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Some(Ok((reparameterize(upper, &map, &next)?, values))))
        }
        other => Ok(other),
    }
}

/// An exponential's derivation preserves each Laurent mode. Reduce each
/// coefficient family in Q(x) and intersect all its residual constraints
/// over Q, instead of requiring the individual columns to be integrable.
fn affine_laurent(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    rhs: &[F],
) -> Result<Option<Result<Affine, usize>>, Error> {
    let k = &level.qx;
    let mut modes = std::collections::BTreeMap::<i64, Vec<F>>::new();
    for (i, f) in rhs.iter().enumerate() {
        let (a, d) = level.parts(f)?;
        let part = super::tower::partition(k, &a, &d, true)?;
        if !part.rest.is_zero() {
            return Ok(None);
        }
        for (j, c) in part
            .poly
            .coefficients()
            .iter()
            .enumerate()
            .map(|(j, c)| (j as i64, c))
            .chain(
                part.principal
                    .coefficients()
                    .iter()
                    .enumerate()
                    .map(|(j, c)| (j as i64 - part.order as i64, c)),
            )
        {
            if !k.is_zero(c) {
                modes.entry(j).or_insert_with(|| vec![k.zero(); rhs.len()])[i] = c.clone();
            }
        }
    }
    if let Some(previous) = &level.previous {
        return recursive_laurent(level, previous, upper, rhs.len(), modes);
    }
    let max_mode = modes.keys().map(|p| p.unsigned_abs()).max().unwrap_or(0) as usize;
    let mut residues = vec![upper.zero(); rhs.len()];
    let mut values = vec![upper.zero(); rhs.len()];
    for (power, f) in modes {
        upper.check()?;
        let columns = if power == 0 {
            f.iter()
                .map(|column| base::primitive_part(k, column))
                .collect::<Result<Vec<_>, _>>()?
        } else {
            let rate = k.multiply(&level.h, &k.integer(power)?)?;
            let Some(columns) = base::exponential_columns(k, &rate, &f)? else {
                return Ok(None);
            };
            columns
        };
        let t = level.at(
            upper,
            &P::monomial(k, k.one(), power.unsigned_abs() as usize),
        )?;
        let lift = |c: &F| {
            let c = level.promote(upper, c)?;
            if power < 0 {
                upper.divide(&c, &t)
            } else {
                upper.multiply(&c, &t)
            }
        };
        for ((value, residue), (v, r)) in values.iter_mut().zip(&mut residues).zip(columns) {
            *value = upper.add(value, &lift(&v)?)?;
            *residue = upper.add(residue, &lift(&r)?)?;
        }
    }
    // Each mode's image was cleared by its own common nonzero factor.
    // Even with different factors, the Laurent monomials are independent.
    let mut map = coordinates(upper, rhs.len() - 1);
    let mut values = values
        .into_iter()
        .map(|v| P::constant(upper, v))
        .collect::<Vec<_>>();
    if !constrain(upper, residues, [&mut map, &mut values])? {
        return Ok(Some(Err(max_mode)));
    }
    Ok(Some(Ok((map, values))))
}

fn recursive_laurent(
    level: &Lower<'_, '_>,
    previous: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    n: usize,
    modes: std::collections::BTreeMap<i64, Vec<F>>,
) -> Result<Option<Result<Affine, usize>>, Error> {
    let k = &level.qx;
    let mut map = coordinates(k, n - 1);
    let mut values = vec![P::zero(); n];
    for (power, coefficients) in modes {
        let f = coefficients
            .into_iter()
            .map(|c| P::constant(k, c))
            .collect::<Vec<_>>();
        let f = reparameterize(k, &f, &map)?
            .iter()
            .map(|p| p.coefficient(k, 0))
            .collect::<Vec<_>>();
        if f.iter().all(|v| k.is_zero(v)) {
            continue;
        }
        let solved = if power == 0 {
            primitive_family(previous, k, &f)?
        } else {
            let rate = k.multiply(&level.h, &k.integer(power)?)?;
            exponential_family(previous, k, &rate, &f)?
        };
        let (next, modes) = match solved {
            Some(Ok(solved)) => solved,
            Some(Err(_)) => return Ok(Some(Err(power.unsigned_abs() as usize))),
            None => return Ok(None),
        };
        map = reparameterize(k, &map, &next)?;
        let next = next
            .iter()
            .map(|q| p::map(k, upper, q, |c| level.promote(upper, c)))
            .collect::<Result<Vec<_>, _>>()?;
        values = reparameterize(upper, &values, &next)?;
        let t = level.at(
            upper,
            &P::monomial(k, k.one(), power.unsigned_abs() as usize),
        )?;
        for (value, mode) in values.iter_mut().zip(modes) {
            let c = level.promote(upper, &mode.coefficient(k, 0))?;
            let term = if power < 0 {
                upper.divide(&c, &t)?
            } else {
                upper.multiply(&c, &t)?
            };
            *value = p::add(upper, value, &P::constant(upper, term))?;
        }
    }
    let map = map
        .iter()
        .map(|column| p::map(k, upper, column, |c| level.promote(upper, c)))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Some(Ok((map, values))))
}

/// Solve a family of RDEs with the same exact rate D(u).
fn exponential_family(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    rate: &F,
    rhs: &[F],
) -> Result<Option<Result<Affine, usize>>, Error> {
    exponential_family_with_log(level, upper, rate, rhs, None)
}

fn exponential_family_with_log(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    rate: &F,
    rhs: &[F],
    log: Option<&shifted::LogRate<'_>>,
) -> Result<Option<Result<Affine, usize>>, Error> {
    if log.is_none()
        && let Some(result) = independent::affine(level, upper, rate, rhs)?
    {
        return Ok(Some(result));
    }
    let k = &level.qx;
    let (h, hd) = level.parts(rate)?;
    let grows = h.degree_or_zero() > hd.degree_or_zero();
    let at_infinity = k.divide(
        &h.coefficient(k, hd.degree_or_zero()),
        &hd.leading_coefficient(k),
    )?;
    let mut inherited = None;
    if !grows && !level.exp && !k.is_zero(&at_infinity) {
        if let Some(log) = log {
            match shifted::primitive_infinity(level, &at_infinity, log)? {
                shifted::PrimitiveInfinity::Gauge {
                    homogeneous,
                    leading,
                } => {
                    let argument = upper.divide(log.argument, &level.promote(upper, &leading)?)?;
                    let log = shifted::LogRate {
                        argument: &argument,
                        scale: log.scale.clone(),
                    };
                    let gauge = level.promote(upper, &k.inverse(&homogeneous)?)?;
                    let rate = upper.subtract(rate, &level.promote(upper, &at_infinity)?)?;
                    return gauge_family(level, upper, &rate, rhs, &gauge, Some(&log));
                }
                shifted::PrimitiveInfinity::Injective(log) => inherited = log,
                shifted::PrimitiveInfinity::Limit => return Ok(None),
            }
        } else {
            match primitive_rate(level, &at_infinity)? {
                PrimitiveRate::Gauge { factor, shift } => {
                    let factor = level.promote(upper, &factor)?;
                    let rate = upper.subtract(rate, &level.promote(upper, &shift)?)?;
                    return gauge_family(level, upper, &rate, rhs, &factor, None);
                }
                PrimitiveRate::Injective(log) => inherited = log,
                PrimitiveRate::Unsupported => return Ok(None),
            }
        }
    } else if !grows
        && level.exp
        && let Some(log) = log
    {
        inherited = Some((shifted::coefficient(level, log, true)?, log.scale.clone()));
    }
    let lower_log = inherited
        .as_ref()
        .map(|(argument, scale)| shifted::LogRate {
            argument,
            scale: scale.clone(),
        });
    let parts = rhs
        .iter()
        .map(|f| level.parts(f))
        .collect::<Result<Vec<_>, _>>()?;
    // A common denominator clears every possible solution: at a normal
    // prime the exact rate cannot have a simple pole. At the special
    // prime there can also be a pole from the homogeneous leading mode.
    let mut d = P::constant(k, k.one());
    for (_, divisor) in &parts {
        let shared = p::gcd(k, &d, divisor)?;
        d = p::multiply(k, &d, &p::divide_with_remainder(k, divisor, &shared)?.0)?;
    }
    if let Some(log) = log {
        let Some(bound) = shifted::normal_bound(level, log, d)? else {
            return Ok(None);
        };
        d = bound;
    }
    let Some(d) = level.special_denominator(&h, &hd, d, log)? else {
        return Ok(None);
    };
    let m = p::subtract(
        k,
        &p::multiply(k, &h, &d)?,
        &p::multiply(k, &hd, &level.derive_polynomial(&d)?)?,
    )?;
    let v = p::multiply(k, &hd, &d)?;
    let common = p::multiply(k, &v, &d)?;
    let mut residuals = parts
        .iter()
        .map(|(a, divisor)| p::multiply(k, a, &p::divide_with_remainder(k, &common, divisor)?.0))
        .collect::<Result<Vec<_>, _>>()?;
    let mut map = coordinates(k, rhs.len() - 1);
    let mut values;
    if grows {
        // Multiplication by m dominates differentiation; each column
        // projects onto the polynomial image without any new constants.
        values = Vec::with_capacity(rhs.len());
        for r in &mut residuals {
            let (y, remainder) = growing_column(level, &m, &v, std::mem::replace(r, P::zero()))?;
            *r = remainder;
            values.push(y);
        }
    } else if !level.exp && k.is_zero(&at_infinity) {
        // Since D(u) vanishes at primitive infinity, its 1/t
        // coefficient can only be an exact derivative in the lower
        // field. It cannot cancel a nonzero integer multiple of Dt
        // in the next equation. The only extra mode in y is constant.
        let limit = residuals
            .iter()
            .filter_map(Polynomial::degree)
            .max()
            .map_or(0, |n| (n + 1).saturating_sub(v.degree_or_zero()))
            .max(d.degree_or_zero());
        let limit = if let Some(log) = log {
            let Some(limit) = shifted::primitive_limit(level, log, d.degree_or_zero(), limit)?
            else {
                return Ok(None);
            };
            limit
        } else {
            limit
        };
        let Some(solved) = primitive_modes(level, &v, &m, residuals, limit)? else {
            return Ok(None);
        };
        match solved {
            Ok(solution) => (map, values) = solution,
            Err(degree) => return Ok(Some(Err(degree))),
        }
        residuals = vec![];
    } else {
        let at_infinity = if level.exp {
            let n = k.integer(d.degree_or_zero() as i64)?;
            k.subtract(&at_infinity, &k.multiply(&level.h, &n)?)?
        } else {
            at_infinity
        };
        let lc = d.leading_coefficient(k);
        let lead = k.multiply(&v.leading_coefficient(k), &lc)?;
        let Some(solved) = bounded_modes(
            level,
            &m,
            &v,
            (&at_infinity, &lc, &lead),
            (log, lower_log.as_ref(), d.degree_or_zero()),
            residuals,
        )?
        else {
            return Ok(None);
        };
        match solved {
            Ok(solution) => (map, values, residuals) = solution,
            Err(degree) => return Ok(Some(Err(degree))),
        }
    }
    while let Some(degree) = residuals.iter().filter_map(Polynomial::degree).max() {
        let remainder = residuals.iter().map(|r| r.coefficient(k, degree)).collect();
        if !constrain(k, remainder, [&mut map, &mut residuals, &mut values])? {
            return Ok(Some(Err(degree)));
        }
    }
    let denominator = level.at(upper, &d)?;
    let map = map
        .iter()
        .map(|q| p::map(k, upper, q, |c| level.promote(upper, c)))
        .collect::<Result<Vec<_>, _>>()?;
    let values = values
        .iter()
        .map(|y| {
            Ok(P::constant(
                upper,
                upper.divide(&level.at(upper, y)?, &denominator)?,
            ))
        })
        .collect::<Result<Vec<_>, Error>>()?;
    Ok(Some(Ok((map, values))))
}

/// z = factor*y, so (D+rate)z = factor*f after removing Dlog(factor).
fn gauge_family(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    rate: &F,
    rhs: &[F],
    factor: &F,
    log: Option<&shifted::LogRate<'_>>,
) -> Result<Option<Result<Affine, usize>>, Error> {
    let rhs = rhs
        .iter()
        .map(|f| upper.multiply(factor, f))
        .collect::<Result<Vec<_>, _>>()?;
    match exponential_family_with_log(level, upper, rate, &rhs, log)? {
        Some(Ok((map, values))) => {
            let inverse = upper.inverse(factor)?;
            let values = values
                .iter()
                .map(|v| p::scale(upper, v, &inverse))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Some(Ok((map, values))))
        }
        other => Ok(other),
    }
}

enum PrimitiveRate {
    Gauge { factor: F, shift: F },
    Injective(Option<(F, verin_kernel::Rational)>),
    Unsupported,
}

/// For a primitive monomial s, the polynomial part of u at s-infinity
/// is c*s + u0 if Du is bounded there. Split the constant term of Du
/// into c*Ds and an exact lower derivative. A rational gauge removes
/// c*Ds, or the whole rate if it is a rational logarithmic derivative.
fn primitive_rate(level: &Lower<'_, '_>, rate: &F) -> Result<PrimitiveRate, Error> {
    use log_derivative::Product;
    let k = &level.qx;
    let (_, c) = match &level.previous {
        Some(previous) => match previous.limited(k, &level.h, rate)? {
            Decision::Elementary(pair) => pair,
            _ => return Ok(PrimitiveRate::Unsupported),
        },
        None => match base::limited(k, &level.h, rate)? {
            Some(pair) => pair,
            None => return Ok(PrimitiveRate::Unsupported),
        },
    };
    if k.is_zero(&c) {
        return Ok(match &level.previous {
            Some(previous) => match log_derivative::exact_product(previous, k, rate)? {
                Product::Value(factor) => PrimitiveRate::Gauge {
                    factor,
                    shift: rate.clone(),
                },
                Product::Irrational => PrimitiveRate::Injective(None),
                Product::Limit => PrimitiveRate::Unsupported,
            },
            // At the base, no nonzero exact rate is a log derivative.
            None => PrimitiveRate::Injective(None),
        });
    }
    let Some(c0) = k.as_rational(&c) else {
        k.check()?;
        return Ok(PrimitiveRate::Unsupported);
    };
    let shift = k.multiply(&c, &level.h)?;
    match log_derivative::rational_product(k, [level.argument.clone()], std::slice::from_ref(&c0))?
    {
        Product::Value(factor) => return Ok(PrimitiveRate::Gauge { factor, shift }),
        Product::Irrational => {}
        Product::Limit => return Ok(PrimitiveRate::Unsupported),
    }
    if let Some(previous) = &level.previous {
        let exact = k.subtract(&shift, rate)?;
        let logarithm = shifted::LogRate {
            argument: &level.argument,
            scale: c0.negate(),
        };
        match log_derivative::shifted_product(previous, k, &exact, &logarithm)? {
            Product::Value(factor) => {
                return Ok(PrimitiveRate::Gauge {
                    factor,
                    shift: rate.clone(),
                });
            }
            Product::Irrational => {}
            Product::Limit => return Ok(PrimitiveRate::Unsupported),
        }
    }
    Ok(PrimitiveRate::Injective(Some((level.argument.clone(), c0))))
}

type Modes = (Vec<P>, Vec<P>, Vec<P>);

/// A bounded exact rate. Modes descend to affine RDEs over the lower
/// field. For an exponential monomial there may be one resonance; there
/// a homogeneous factor converts the RDE to affine primitive integration.
fn bounded_modes(
    level: &Lower<'_, '_>,
    m: &P,
    v: &P,
    (at_infinity, lc, lead): (&F, &F, &F),
    (log, lower_log, denominator_degree): (
        Option<&shifted::LogRate<'_>>,
        Option<&shifted::LogRate<'_>>,
        usize,
    ),
    mut r: Vec<P>,
) -> Result<Option<Result<Modes, usize>>, Error> {
    let k = &level.qx;
    let shift = v.degree_or_zero();
    let mut pivot = if level.exp {
        let max_rhs = r.iter().filter_map(Polynomial::degree).max().unwrap_or(0);
        let limit = denominator_degree.max(max_rhs.saturating_add(1).saturating_sub(shift));
        match shifted::resonance(level, at_infinity, 1, log, limit)? {
            log_derivative::Resonance::None => None,
            log_derivative::Resonance::Limit => return Ok(None),
            log_derivative::Resonance::Mode { index, homogeneous } => Some((index, homogeneous)),
        }
    } else {
        None
    };
    let mut map = coordinates(k, r.len() - 1);
    let mut values = vec![P::zero(); r.len()];
    while let Some(j) = r
        .iter()
        .filter_map(|r| r.degree()?.checked_sub(shift))
        .chain(pivot.as_ref().map(|(j, _)| *j))
        .max()
    {
        k.check()?;
        let degree = shift + j;
        let rhs = r
            .iter()
            .map(|c| k.divide(&c.coefficient(k, degree), lead))
            .collect::<Result<Vec<_>, _>>()?;
        let (gauge, solved) = if pivot.as_ref().is_some_and(|(i, _)| *i == j) {
            let (_, g) = pivot.take().expect("resonant pivot");
            let rhs = rhs
                .iter()
                .map(|f| k.divide(f, &g))
                .collect::<Result<Vec<_>, _>>()?;
            let solved = match &level.previous {
                Some(previous) => primitive_family(previous, k, &rhs)?,
                None => base_family(k, None, &rhs)?,
            };
            (Some(g), solved)
        } else {
            let q = if level.exp {
                k.add(at_infinity, &k.multiply(&level.h, &k.integer(j as i64)?)?)?
            } else {
                at_infinity.clone()
            };
            let solved = match &level.previous {
                Some(previous) => exponential_family_with_log(previous, k, &q, &rhs, lower_log)?,
                None => base_family(k, Some(&q), &rhs)?,
            };
            (None, solved)
        };
        let (next, mut modes) = match solved {
            Some(Ok(solution)) => solution,
            Some(Err(_)) => return Ok(Some(Err(j))),
            None => return Ok(None),
        };
        map = reparameterize(k, &map, &next)?;
        values = reparameterize(k, &values, &next)?;
        r = reparameterize(k, &r, &next)?;
        if let Some(g) = gauge {
            for c in &mut modes {
                *c = p::scale(k, c, &g)?;
            }
            map.push(P::zero());
            r.push(P::zero());
            values.push(P::zero());
            modes.push(P::constant(k, g));
        }
        for ((term, value), coefficient) in r.iter_mut().zip(&mut values).zip(modes) {
            let q = P::monomial(k, k.multiply(lc, &coefficient.coefficient(k, 0))?, j);
            if q.is_zero() {
                continue;
            }
            let image = p::add(
                k,
                &p::multiply(k, m, &q)?,
                &p::multiply(k, v, &level.derive_polynomial(&q)?)?,
            )?;
            *term = p::subtract(k, term, &image)?;
            *value = p::add(k, value, &q)?;
        }
        if r.iter().any(|r| r.degree().is_some_and(|n| n >= degree)) {
            return Ok(None);
        }
    }
    Ok(Some(Ok((map, values, r))))
}

fn base_family(
    k: &K<'_, '_>,
    q: Option<&F>,
    rhs: &[F],
) -> Result<Option<Result<Affine, usize>>, Error> {
    let columns = match q {
        Some(q) => match base::exponential_columns(k, q, rhs)? {
            Some(columns) => columns,
            None => return Ok(None),
        },
        None => rhs
            .iter()
            .map(|f| base::primitive_part(k, f))
            .collect::<Result<Vec<_>, _>>()?,
    };
    let (mut values, residuals): (Vec<_>, Vec<_>) = columns
        .into_iter()
        .map(|(v, r)| (P::constant(k, v), r))
        .unzip();
    let mut map = coordinates(k, rhs.len() - 1);
    if !constrain(k, residuals, [&mut map, &mut values])? {
        return Ok(Some(Err(0)));
    }
    Ok(Some(Ok((map, values))))
}

/// Project a polynomial onto the image of vD+m when deg(m) > deg(v).
pub(super) fn growing_column(
    level: &Lower<'_, '_>,
    m: &P,
    v: &P,
    mut r: P,
) -> Result<(P, P), Error> {
    let k = &level.qx;
    let degree = m.degree_or_zero();
    let lead = m.leading_coefficient(k);
    let mut y = P::zero();
    while let Some(j) = r.degree().and_then(|n| n.checked_sub(degree)) {
        k.check()?;
        let q = P::monomial(k, k.divide(&r.leading_coefficient(k), &lead)?, j);
        let image = p::add(
            k,
            &p::multiply(k, m, &q)?,
            &p::multiply(k, v, &level.derive_polynomial(&q)?)?,
        )?;
        r = p::subtract(k, &r, &image)?;
        y = p::add(k, &y, &q)?;
    }
    Ok((y, r))
}

/// Eliminate the constant parameters from sum(residual[i] * C[i])=0,
/// with C[0]=1. Compare rational leading monomials over Q and apply
/// each substitution to all carried affine vectors.
pub(super) fn constrain<const N: usize>(
    k: &K<'_, '_>,
    mut residual: Vec<F>,
    mut affine: [&mut Vec<P>; N],
) -> Result<bool, Error> {
    let q = &crate::field::RationalField { ctx: k.ctx };
    loop {
        k.check()?;
        let leaders = residual
            .iter()
            .map(|f| log_derivative::leading(k, f))
            .collect::<Result<Vec<_>, _>>()?;
        let Some(degree) = leaders
            .iter()
            .filter_map(|x| x.as_ref().map(|(d, _)| d))
            .max()
        else {
            return Ok(true);
        };
        let mut coefficients = leaders
            .iter()
            .map(|x| match x {
                Some((d, c)) if d == degree => c.clone(),
                _ => q.zero(),
            })
            .collect::<Vec<_>>();
        let Some(pivot) = (1..coefficients.len()).find(|&i| !q.is_zero(&coefficients[i])) else {
            return Ok(false);
        };
        let leading = coefficients.remove(pivot);
        let column = residual.remove(pivot);
        let constants = coefficients
            .into_iter()
            .map(|c| q.divide(&c.negate(), &leading).map(|c| k.rational(&c)))
            .collect::<Result<Vec<_>, _>>()?;
        for (r, factor) in residual.iter_mut().zip(&constants) {
            *r = k.add(r, &k.multiply(&column, factor)?)?;
        }
        for vector in &mut affine {
            let replaced = vector.remove(pivot);
            for (p, factor) in vector.iter_mut().zip(&constants) {
                *p = p::add(k, p, &p::scale(k, &replaced, factor)?)?;
            }
        }
    }
}
