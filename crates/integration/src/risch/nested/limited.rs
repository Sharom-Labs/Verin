//! Parametric limited integration in a tower. A primitive monomial t
//! adds a free coefficient of Dt in the constant mode. Carry this along
//! with the requested logarithmic derivatives until normal residues (or
//! rational-base residues) determine their constant coefficients.
use super::*;

type Solution = (F, Vec<F>);

pub(super) fn descend(
    level: Option<&Lower<'_, '_>>,
    k: &K<'_, '_>,
    rates: &[F],
    f: &F,
) -> Result<Decision<Solution>, Error> {
    if let [h] = rates {
        if k.is_zero(h) {
            let v = match level {
                Some(level) => level.primitive(k, f)?,
                None => match base::primitive(k, f)? {
                    Some(v) => Decision::Elementary(v),
                    None => Decision::NonElementary(Obstruction::RationalBaseResidues),
                },
            };
            return Ok(match v {
                Decision::Elementary(v) => Decision::Elementary((v, vec![k.zero()])),
                Decision::NonElementary(reason) => Decision::NonElementary(reason),
                Decision::Unsupported => Decision::Unsupported,
            });
        }
        let value = match level {
            Some(level) => level.limited(k, h, f)?,
            None => match base::limited(k, h, f)? {
                Some(pair) => Decision::Elementary(pair),
                None => Decision::NonElementary(Obstruction::LimitedNormalResidues),
            },
        };
        return Ok(match value {
            Decision::Elementary((v, c)) => Decision::Elementary((v, vec![c])),
            Decision::NonElementary(reason) => Decision::NonElementary(reason),
            Decision::Unsupported => Decision::Unsupported,
        });
    }
    if let Some(level) = level {
        return tower(level, k, rates, f);
    }
    let mut map = coordinates(k, rates.len());
    let (mut v, r) = base::primitive_part(k, f)?;
    let mut columns = Vec::with_capacity(rates.len() + 1);
    let mut exact = Vec::with_capacity(rates.len());
    columns.push(r);
    for h in rates {
        let (value, residue) = base::primitive_part(k, h)?;
        exact.push(value);
        columns.push(k.negate(&residue)?);
    }
    if !bounded::constrain(k, columns, [&mut map])? {
        return Ok(Decision::NonElementary(Obstruction::LimitedNormalResidues));
    }
    let constants = read(k, &map[0], rates.len());
    for (c, h) in constants.iter().zip(&exact) {
        if !k.is_zero(c) && !k.is_zero(h) {
            v = k.subtract(&v, &k.multiply(c, h)?)?;
        }
    }
    Ok(Decision::Elementary((v, constants)))
}

fn coordinates(k: &K<'_, '_>, n: usize) -> Vec<P> {
    std::iter::once(P::zero())
        .chain((0..n).map(|i| P::monomial(k, k.one(), i)))
        .collect()
}

fn read(k: &K<'_, '_>, p: &P, n: usize) -> Vec<F> {
    (0..n).map(|i| p.coefficient(k, i)).collect()
}

pub(super) fn tower(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    rates: &[F],
    f: &F,
) -> Result<Decision<Solution>, Error> {
    let k = &level.qx;
    let Some((partition, normal, mut exact)) = normal_part(level, upper, f)? else {
        return Ok(Decision::Unsupported);
    };
    let mut columns = vec![normal];
    let mut constants = Vec::with_capacity(rates.len());
    let mut primitives = Vec::with_capacity(rates.len());
    for h in rates {
        let (a, d) = level.parts(h)?;
        let part = super::tower::partition(k, &a, &d, level.exp)?;
        if part.normal.degree_or_zero() > 12 {
            return Ok(Decision::Unsupported);
        }
        if part.principal.is_zero()
            && part.poly.degree_or_zero() == 0
            && (part.normal.degree_or_zero() <= 1
                || p::gcd(k, &part.normal, &p::derivative(k, &part.normal)?)?.degree_or_zero() == 0)
        {
            // The common unshifted logarithmic column is already fully
            // reduced. Do not build a zero primitive or solve its modes.
            let residue = upper.divide(
                &level.at(upper, &part.rest)?,
                &level.at(upper, &part.normal)?,
            )?;
            columns.push(upper.negate(&residue)?);
            constants.push(part.poly.coefficient(k, 0));
            primitives.push(upper.zero());
        } else {
            let (part, normal, rational) = reduce_normal(level, upper, part)?;
            // Descending Dlog pays an exact derivative from the exponential
            // degree term. Its finite and nonconstant modes must be removed
            // before deciding the one constant that multiplies the rate.
            let Decision::Elementary((modes, constant)) = level.split_modes(upper, part)? else {
                return Ok(Decision::Unsupported);
            };
            columns.push(upper.negate(&normal)?);
            constants.push(constant);
            primitives.push(upper.add(&rational, &modes)?);
        }
    }
    let mut map = coordinates(upper, rates.len());
    if !bounded::constrain(upper, columns, [&mut map])? {
        return Ok(Decision::NonElementary(Obstruction::LimitedNormalResidues));
    }
    let (w, constant) = match level.split_modes(upper, partition)? {
        Decision::Elementary(value) => value,
        Decision::NonElementary(reason) => return Ok(Decision::NonElementary(reason)),
        Decision::Unsupported => return Ok(Decision::Unsupported),
    };
    let combine = |column: &P| -> Result<F, Error> {
        let mut term = k.zero();
        for (j, h) in constants.iter().enumerate() {
            let c = column.coefficient(upper, j);
            let Some(c) = upper.as_rational(&c) else {
                upper.check()?;
                return Err(crate::internal(
                    "limited integration produced a nonconstant parameter",
                ));
            };
            term = k.add(&term, &k.multiply(h, &k.rational(&c))?)?;
        }
        Ok(term)
    };
    let constant = k.subtract(&constant, &combine(&map[0])?)?;
    let mut next = map[1..]
        .iter()
        .map(combine)
        .collect::<Result<Vec<_>, _>>()?;
    if !level.exp {
        next.push(level.h.clone());
    }
    let (v, mut c) = match descend(level.previous.as_deref(), k, &next, &constant)? {
        Decision::Elementary(value) => value,
        other => return Ok(other),
    };
    let mut v = level.promote(upper, &v)?;
    if !level.exp {
        let linear = c.pop().expect("rate of the primitive monomial");
        v = upper.add(&v, &level.at(upper, &P::monomial(k, linear, 1))?)?;
    }
    let mut result = map.remove(0);
    for (column, coefficient) in map.iter().zip(c) {
        result = p::add(
            upper,
            &result,
            &p::scale(upper, column, &level.promote(upper, &coefficient)?)?,
        )?;
    }
    let coefficients = read(upper, &result, rates.len());
    for (c, primitive) in coefficients.iter().zip(&primitives) {
        if !upper.is_zero(c) && !upper.is_zero(primitive) {
            exact = upper.subtract(&exact, &upper.multiply(c, primitive)?)?;
        }
    }
    Ok(Decision::Elementary((
        upper.add(&exact, &upper.add(&w, &v)?)?,
        coefficients,
    )))
}

fn normal_part(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    f: &F,
) -> Result<Option<(Partition, F, F)>, Error> {
    let k = &level.qx;
    let (a, d) = level.parts(f)?;
    let partition = super::tower::partition(k, &a, &d, level.exp)?;
    if partition.normal.degree_or_zero() > 12 {
        return Ok(None);
    }
    reduce_normal(level, upper, partition).map(Some)
}

fn reduce_normal(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    mut partition: Partition,
) -> Result<(Partition, F, F), Error> {
    let k = &level.qx;
    let r = rational::hermite::differential(k, &partition.rest, &partition.normal, |v| {
        level.derive_polynomial(v)
    })?;
    let (extra, normal) = p::divide_with_remainder(k, &r.remaining, &r.squarefree)?;
    partition.poly = p::add(k, &partition.poly, &extra)?;
    Ok((
        partition,
        upper.divide(&level.at(upper, &normal)?, &level.at(upper, &r.squarefree)?)?,
        upper.divide(
            &level.at(upper, &r.numerator)?,
            &level.at(upper, &r.denominator)?,
        )?,
    ))
}
