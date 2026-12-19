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
    let mut degree = target.degree().and_then(|n| n.checked_sub(shift));
    let mut homogeneous = None;
    if lower.exp {
        match shifted::resonance(lower, &at_infinity, 1, log)? {
            log_derivative::Resonance::None => {}
            log_derivative::Resonance::Limit => return Ok(None),
            log_derivative::Resonance::Mode {
                index,
                homogeneous: value,
            } => {
                degree = degree.max(Some(index));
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
        if limit > 128 {
            return Ok(None);
        }
        return primitive_modes(lower, v, m, target, limit);
    }
    if degree.is_some_and(|n| n > 128) {
        return Ok(None);
    }

    let mut r = [target, P::zero()];
    let mut b = [P::zero(), P::zero()];
    let mut free = false;
    let fix = |array: &mut [P; 2], c: &F| -> Result<(), Error> {
        array[0] = p::add(k, &array[0], &p::scale(k, &array[1], c)?)?;
        array[1] = P::zero();
        Ok(())
    };
    if let Some(limit) = degree {
        for j in (0..=limit).rev() {
            k.check()?;
            let q = if lower.exp {
                k.add(&at_infinity, &k.multiply(&lower.h, &k.integer(j as i64)?)?)?
            } else {
                at_infinity.clone()
            };
            let f0 = k.divide(&r[0].coefficient(k, shift + j), &lead)?;
            let f1 = k.divide(&r[1].coefficient(k, shift + j), &lead)?;
            let cs = if let Some((_, g)) = homogeneous.as_ref().filter(|(i, _)| *i == j) {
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

/// Under a primitive lower monomial with zero leading coefficient each
/// mode may introduce an integration constant. Keep the entire affine
/// space and intersect it with the successive rational residue equations.
fn primitive_modes(
    lower: &Lower<'_, '_>,
    v: &P,
    m: &P,
    target: P,
    limit: usize,
) -> Result<Option<Result<P, usize>>, Error> {
    let k = &lower.qx;
    let shift = v.degree_or_zero();
    let lead = v.leading_coefficient(k);
    let mut r = vec![target];
    let mut b = vec![P::zero()];
    let as_constant = |c| P::constant(k, c);
    for j in (0..=limit).rev() {
        k.check()?;
        let mut values = Vec::with_capacity(r.len());
        let mut residues = Vec::with_capacity(r.len());
        for term in &r {
            let rhs = k.divide(&term.coefficient(k, shift + j), &lead)?;
            let (primitive, residue) = match &lower.previous {
                Some(previous) => {
                    let Some(parts) = previous.primitive_normal(k, &rhs)? else {
                        return Ok(None);
                    };
                    parts
                }
                None => base::primitive_part(k, &rhs)?,
            };
            values.push(as_constant(primitive));
            residues.push(residue);
        }
        if !constrain(k, residues, [&mut b, &mut r, &mut values])? {
            return Ok(Some(Err(j)));
        }
        if let Some(previous) = &lower.previous {
            let mut impossible = false;
            for (i, (value, term)) in values.iter_mut().zip(&r).enumerate() {
                let rhs = k.divide(&term.coefficient(k, shift + j), &lead)?;
                let g = value.coefficient(k, 0);
                let rest = k.subtract(&rhs, &previous.derive(k, &g)?)?;
                match previous.primitive(k, &rest)? {
                    Decision::Elementary(w) => *value = as_constant(k.add(&g, &w)?),
                    Decision::NonElementary(_) if i == 0 => impossible = true,
                    _ => return Ok(None),
                }
            }
            if impossible {
                return Ok(Some(Err(j)));
            }
        }
        b.push(P::zero());
        r.push(P::zero());
        values.push(as_constant(k.one()));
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
        if !constrain(k, residual, [&mut b, &mut r])? {
            return Ok(Some(Err(j)));
        }
    }
    // All remaining free parameters can take value zero.
    Ok(Some(Ok(b.swap_remove(0))))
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
