//! Remove rational linear dependencies between rational exponential
//! arguments. Using exp(u/d) as a generator makes each substitution an
//! integer power identity, also for complex x. Do not combine principal
//! logarithms by an analogous substitution: they would need branch data.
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
    let mut common = Q::constant(q, q.one());
    for &(t, u, _) in heads {
        let Some(f) = tower::read(k, b.variable, t, t, u)? else {
            return Ok(None);
        };
        let (a, d) = base::parts(q, &f.u)?;
        common = p::multiply(q, &common, &d)?;
        arguments.push((a, d));
    }
    // Clear the same denominator in every argument. Row elimination keeps
    // the preimage of each pivot in the already chosen arguments.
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
            basis.push(heads[i]);
            image = unit;
        }
        coordinates.push(image);
    }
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

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
