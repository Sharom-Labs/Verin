//! Rational dependencies between transcendental generators. Exponential
//! coordinates need only integer powers; principal logarithms require
//! an exact multiplicative relation and a proved real positive branch.
use super::*;
use crate::field::RationalField;
use verin_kernel::Rational;

type Q = Polynomial<Rational>;
type Generators = Vec<(Expr, Expr, bool)>;

pub(super) fn normalize(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
) -> Result<Option<(Expr, Generators)>, Error> {
    if !(2..=16).contains(&heads.len()) || heads.iter().any(|h| !h.2) {
        return Ok(None);
    }
    let ctx = b.ctx;
    let k = &K::new(ctx, 1);
    let q = &RationalField { ctx };
    let mut arguments = Vec::with_capacity(heads.len());
    for &(t, u, _) in heads {
        let Some(f) = tower::read(k, b.variable, t, t, u)? else {
            return Ok(None);
        };
        arguments.push(base::parts(q, &f.u)?);
    }
    let (indices, coordinates) = linear_coordinates(q, arguments)?;
    let basis: Vec<_> = indices.into_iter().map(|i| heads[i]).collect();
    if basis.len() == heads.len() {
        return Ok(None);
    }
    let mut scales = vec![1i64; basis.len()];
    for coordinate in &coordinates {
        for (i, c) in coordinate.coefficients().iter().enumerate() {
            let Some(d) = c.denominator().to_i64().filter(|d| *d <= 64) else {
                return Ok(None);
            };
            scales[i] = d * (scales[i] / gcd(d, scales[i]));
            if scales[i] > 64 {
                return Ok(None);
            }
        }
    }
    let mut generators = Vec::with_capacity(basis.len());
    for ((t, u, exp), scale) in basis.into_iter().zip(&scales) {
        if *scale == 1 {
            generators.push((t, u, exp));
        } else {
            let u = b.divide(u, b.integer(*scale)?)?;
            generators.push((b.function("exp", u)?, u, true));
        }
    }
    let mut replacements = Vec::with_capacity(heads.len());
    for (coordinate, &(t, _, _)) in coordinates.into_iter().zip(heads) {
        let mut factors = Vec::new();
        for (i, c) in coordinate.coefficients().iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            let n = q.multiply(c, &q.integer(scales[i])?)?;
            let Some(n) = n.numerator().to_i64().filter(|n| n.unsigned_abs() <= 64) else {
                return Ok(None);
            };

            factors.push(ctx.power(generators[i].0, b.integer(n)?)?);
        }
        let replacement = b.multiply(&factors)?;
        if replacement != t {
            replacements.push((t, replacement));
        }
    }
    let reduced = verin_rewriting::substitute_exact(ctx, e, &replacements)?;
    Ok(Some((reduced, generators)))
}

/// Clear the denominators and retain the coordinates of the original
/// rows in the selected independent rows.
fn linear_coordinates(
    q: &RationalField<'_, '_>,
    arguments: Vec<Pair<Rational>>,
) -> Result<(Vec<usize>, Vec<Q>), Error> {
    let common = arguments
        .iter()
        .try_fold(Q::constant(q, q.one()), |common, (_, d)| {
            p::multiply(q, &common, d)
        })?;
    let mut pivots = std::collections::BTreeMap::<usize, Pair<Rational>>::new();
    let mut basis = Vec::new();
    let mut coordinates = Vec::new();
    for (i, (a, d)) in arguments.into_iter().enumerate() {
        let mut row = p::multiply(q, &a, &p::divide_with_remainder(q, &common, &d)?.0)?;
        let mut image = Q::zero();
        while let Some(j) = row.degree() {
            let Some((v, pre)) = pivots.get(&j) else {
                break;
            };
            let c = q.divide(&row.leading_coefficient(q), &v.leading_coefficient(q))?;
            row = p::subtract(q, &row, &p::scale(q, v, &c)?)?;
            image = p::add(q, &image, &p::scale(q, pre, &c)?)?;
        }
        if let Some(j) = row.degree() {
            let unit = Q::monomial(q, q.one(), basis.len());
            pivots.insert(j, (row, p::subtract(q, &unit, &image)?));
            basis.push(i);
            image = unit;
        }
        coordinates.push(image);
    }
    Ok((basis, coordinates))
}

/// A linear relation between Dlog arguments fixes a multiplicative
/// relation up to a constant. Verify that constant is one and certify
/// positivity before taking real logarithms. Do not apply the identity
/// on a complex branch or discard an additive constant.
pub(super) fn normalize_logarithms(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
) -> Result<Option<Expr>, Error> {
    if heads.iter().filter(|h| !h.2).take(2).count() != 2 {
        return Ok(None);
    }
    let ctx = b.ctx;
    let k = &K::new(ctx, 1);
    let q = &RationalField { ctx };
    let mut rates = Vec::new();
    let mut arguments = Vec::new();
    for &(t, argument, exp) in heads {
        if exp {
            continue;
        }
        if let Some(f) = tower::read(k, b.variable, t, t, argument)? {
            if k.is_zero(&f.u) {
                continue;
            }
            rates.push(base::parts(q, &k.divide(&f.du, &f.u)?)?);
            arguments.push((t, argument, f.u));
        }
    }
    if arguments.len() < 2 {
        return Ok(None);
    }
    let (basis, coordinates) = linear_coordinates(q, rates)?;
    if basis.len() == arguments.len() {
        return Ok(None);
    }
    let Some(always) = ctx.operation("always") else {
        return Ok(None);
    };
    let zero = b.integer(0)?;
    let mut positive = vec![None; arguments.len()];
    let mut proves_positive = |i: usize| -> Result<bool, Error> {
        if let Some(value) = positive[i] {
            return Ok(value);
        }
        let condition = ctx.construct_builtin(B::Greater, &[arguments[i].1, zero])?;
        let result =
            ctx.call(always, &[Value::Expr(condition)])? == Value::Truth(verin_kernel::Truth::True);
        positive[i] = Some(result);
        Ok(result)
    };
    let mut replacements = Vec::new();
    for (i, coordinate) in coordinates.iter().enumerate() {
        if basis.contains(&i) || !proves_positive(i)? {
            continue;
        }
        let Some(identity) = multiplicative_identity(k, &arguments, &basis, coordinate, i)? else {
            continue;
        };
        let mut terms = Vec::new();
        for j in identity {
            if !proves_positive(basis[j])? {
                terms.clear();
                break;
            }
            terms.push(b.multiply(&[
                b.rational(&coordinate.coefficient(q, j))?,
                arguments[basis[j]].0,
            ])?);
        }
        if !terms.is_empty() {
            replacements.push((arguments[i].0, b.add(&terms)?));
        }
    }
    if replacements.is_empty() {
        return Ok(None);
    }
    verin_rewriting::substitute_exact(ctx, e, &replacements).map(Some)
}

fn multiplicative_identity(
    k: &K<'_, '_>,
    arguments: &[(Expr, Expr, F)],
    basis: &[usize],
    coordinates: &Q,
    i: usize,
) -> Result<Option<Vec<usize>>, Error> {
    let Some(scale) = coordinates
        .coefficients()
        .iter()
        .try_fold(1_i64, |scale, c| {
            let d = c.denominator().to_i64().filter(|&d| d <= 64)?;
            let lcm = scale / gcd(scale, d) * d;
            (lcm <= 64).then_some(lcm)
        })
    else {
        return Ok(None);
    };
    let q = &RationalField { ctx: k.ctx };
    let mut right = k.one();
    let mut used = Vec::new();
    for (j, c) in coordinates.coefficients().iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let n = q.multiply(c, &q.integer(scale)?)?;
        let Some(n) = n.numerator().to_i64().filter(|n| n.unsigned_abs() <= 64) else {
            return Ok(None);
        };
        let power = field_power(k, &arguments[basis[j]].2, n)?;
        right = k.multiply(&right, &power)?;
        used.push(j);
    }
    let left = field_power(k, &arguments[i].2, scale)?;
    Ok(k.is_zero(&k.subtract(&left, &right)?).then_some(used))
}

fn field_power(k: &K<'_, '_>, value: &F, n: i64) -> Result<F, Error> {
    let mut base = if n < 0 {
        k.inverse(value)?
    } else {
        value.clone()
    };
    let mut value = k.one();
    let mut n = n.unsigned_abs();
    while n != 0 {
        k.check()?;
        if !n.is_multiple_of(2) {
            value = k.multiply(&value, &base)?;
        }
        n /= 2;
        if n != 0 {
            base = k.multiply(&base, &base)?;
        }
    }
    Ok(value)
}

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
