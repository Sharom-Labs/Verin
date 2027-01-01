//! Linear relations over the rationals between vectors of field elements,
//! and the integer roots of a residue polynomial.
use super::*;
use crate::field::RationalField;
use std::collections::BTreeMap;

type Pivot = (Rational, Vec<F>, Vec<Rational>);

/// The leading monomial of a fraction, as differences of exponents, and its
/// coefficient. The order is compatible with multiplication, so subtracting
/// a multiple with the same leader gives a smaller leader.
fn leading(k: &K<'_, '_>, f: &F) -> Result<Option<(Vec<i64>, Rational)>, Error> {
    let (Some((a, c)), Some((b, d))) = (f.numerator.leading_term(), f.denominator.leading_term())
    else {
        return Ok(None);
    };
    let powers = a
        .exponents()
        .iter()
        .zip(b.exponents())
        .map(|(&a, &b)| i64::from(a) - i64::from(b))
        .collect();
    Ok(Some((
        powers,
        Rational::new(c.clone(), d.clone(), k.ctx.run())?,
    )))
}

/// A basis of all rational `λ` with `Σ λᵢ vectors[i] = 0`. The vectors have
/// equal lengths. Each pivot removes its leader once, so this ends.
pub(super) fn relations(k: &K<'_, '_>, vectors: &[Vec<F>]) -> Result<Vec<Vec<Rational>>, Error> {
    let q = &RationalField { ctx: k.ctx };
    let mut pivots = BTreeMap::<(usize, Vec<i64>), Pivot>::new();
    let mut found = Vec::new();
    for (i, vector) in vectors.iter().enumerate() {
        let mut row = vector.clone();
        let mut image = vec![q.zero(); vectors.len()];
        image[i] = q.one();
        loop {
            k.check()?;
            let Some(j) = row.iter().position(|v| !k.is_zero(v)) else {
                found.push(image);
                break;
            };
            let Some((powers, c)) = leading(k, &row[j])? else {
                return Err(crate::internal("a nonzero element has no leading term"));
            };
            let key = (j, powers);
            let Some((pivot, basis, coordinates)) = pivots.get(&key) else {
                pivots.insert(key, (c, row, image));
                break;
            };
            let ratio = q.divide(&c, pivot)?;
            let scalar = k.rational(&ratio);
            for (value, other) in row.iter_mut().zip(basis).skip(j) {
                *value = k.subtract(value, &k.multiply(other, &scalar)?)?;
            }
            for (value, other) in image.iter_mut().zip(coordinates) {
                *value = q.subtract(value, &q.multiply(&ratio, other)?)?;
            }
        }
    }
    Ok(found)
}

/// Integers that contain every integer root of a nonzero polynomial whose
/// coefficients are given by their components. The coefficient of any one
/// monomial, after clearing denominators, must vanish at such a root. An
/// integer too large for a degree is returned as `i64::MAX`.
pub(super) fn integer_roots(k: &K<'_, '_>, coefficients: &[Vec<F>]) -> Result<Vec<i64>, Error> {
    use crate::rational::Factoring;
    let Some(component) = coefficients
        .last()
        .and_then(|c| c.iter().position(|v| !k.is_zero(v)))
    else {
        return Ok(Vec::new());
    };
    let column: Vec<&F> = coefficients.iter().map(|c| &c[component]).collect();
    let mut common = k.one();
    let mut seen = Vec::new();
    for f in &column {
        if !seen.contains(&&f.denominator) {
            seen.push(&f.denominator);
            let factor = k.polynomial_fraction(f.denominator.clone(), k.one().denominator)?;
            common = k.multiply(&common, &factor)?;
        }
    }
    let cleared = column
        .iter()
        .map(|f| k.multiply(f, &common))
        .collect::<Result<Vec<_>, _>>()?;
    let Some((monomial, _)) = cleared.last().and_then(|f| f.numerator.leading_term()) else {
        return Ok(Vec::new());
    };
    let q = &RationalField { ctx: k.ctx };
    let values = cleared
        .iter()
        .map(|f| {
            f.numerator
                .terms()
                .iter()
                .find(|(m, _)| m == monomial)
                .map_or(Rational::ZERO, |(_, c)| Rational::from_integer(c.clone()))
        })
        .collect();
    let mut roots = Vec::new();
    for factor in q.irreducible_factors(&Polynomial::new(q, values))? {
        if factor.degree() != Some(1) {
            continue;
        }
        let root = q.divide(
            &factor.coefficient(q, 0).negate(),
            &factor.coefficient(q, 1),
        )?;
        if root.is_integer() {
            let sign = if root.signum() < 0 {
                i64::MIN
            } else {
                i64::MAX
            };
            roots.push(root.numerator().to_i64().unwrap_or(sign));
        }
    }
    Ok(roots)
}
