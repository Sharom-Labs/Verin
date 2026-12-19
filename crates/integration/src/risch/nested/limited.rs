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
    let (v, r) = base::primitive_part(k, f)?;
    let mut columns = Vec::with_capacity(rates.len() + 1);
    columns.push(r);
    for h in rates {
        columns.push(k.negate(h)?);
    }
    if !bounded::constrain(k, columns, [&mut map])? {
        return Ok(Decision::NonElementary(Obstruction::LimitedNormalResidues));
    }
    Ok(Decision::Elementary((v, read(k, &map[0], rates.len()))))
}

fn coordinates(k: &K<'_, '_>, n: usize) -> Vec<P> {
    std::iter::once(P::zero())
        .chain((0..n).map(|i| P::monomial(k, k.one(), i)))
        .collect()
}

fn read(k: &K<'_, '_>, p: &P, n: usize) -> Vec<F> {
    (0..n).map(|i| p.coefficient(k, i)).collect()
}

fn tower(
    level: &Lower<'_, '_>,
    upper: &K<'_, '_>,
    rates: &[F],
    f: &F,
) -> Result<Decision<Solution>, Error> {
    let k = &level.qx;
    let (a, d) = level.parts(f)?;
    let mut partition = super::tower::partition(k, &a, &d, level.exp)?;
    if partition.normal.degree_or_zero() > 12 {
        return Ok(Decision::Unsupported);
    }
    let r = rational::hermite::differential(k, &partition.rest, &partition.normal, |v| {
        level.derive_polynomial(v)
    })?;
    let (extra, normal) = p::divide_with_remainder(k, &r.remaining, &r.squarefree)?;
    partition.poly = p::add(k, &partition.poly, &extra)?;
    let mut columns =
        vec![upper.divide(&level.at(upper, &normal)?, &level.at(upper, &r.squarefree)?)?];
    let mut constants = Vec::with_capacity(rates.len());
    for h in rates {
        let (a, d) = level.parts(h)?;
        let part = super::tower::partition(k, &a, &d, level.exp)?;
        // A logarithmic derivative cannot have a pole at the special
        // exponential prime, or contain a positive power at infinity.
        if !part.principal.is_zero() || part.poly.degree_or_zero() != 0 {
            return Ok(Decision::Unsupported);
        }
        let residue = upper.divide(
            &level.at(upper, &part.rest)?,
            &level.at(upper, &part.normal)?,
        )?;
        columns.push(upper.negate(&residue)?);
        constants.push(part.poly.coefficient(k, 0));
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
    let g = upper.divide(
        &level.at(upper, &r.numerator)?,
        &level.at(upper, &r.denominator)?,
    )?;
    Ok(Decision::Elementary((
        upper.add(&g, &upper.add(&w, &v)?)?,
        read(upper, &result, rates.len()),
    )))
}
