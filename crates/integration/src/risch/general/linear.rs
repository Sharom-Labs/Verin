//! Linear relations between vectors of field elements, over the rationals
//! and over the constants, and the integer roots of a residue polynomial.
use super::*;
use crate::field::RationalField;
use std::collections::BTreeMap;
use verin_polynomials::Monomial;

type Pivot = (Rational, Vec<F>, Vec<Rational>);
/// A component of a vector and a monomial in the variables that are no
/// letters.
type Place = (usize, Vec<u32>);
type Row = BTreeMap<Place, F>;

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

/// The elements times one common multiple of their denominators, so that
/// each result is a polynomial.
fn over_common_denominator(k: &K<'_, '_>, elements: &[&F]) -> Result<Vec<F>, Error> {
    let mut common = k.one();
    let mut seen: Vec<&Multi> = Vec::new();
    for f in elements {
        if !seen.contains(&&f.denominator) {
            seen.push(&f.denominator);
            let factor = k.polynomial_fraction(f.denominator.clone(), k.one().denominator)?;
            common = k.multiply(&common, &factor)?;
        }
    }
    elements.iter().map(|f| k.multiply(f, &common)).collect()
}

/// A polynomial as a sum of monomials in the variables before
/// `first_letter`, with coefficients in the letters.
pub(super) fn by_monomials(
    k: &K<'_, '_>,
    first_letter: usize,
    poly: &Multi,
) -> Result<BTreeMap<Vec<u32>, Multi>, Error> {
    let mut groups = BTreeMap::<Vec<u32>, Vec<(Monomial, Integer)>>::new();
    for (monomial, c) in poly.terms() {
        let (outer, letters) = monomial.exponents().split_at(first_letter);
        let mut exponents = vec![0; first_letter];
        exponents.extend_from_slice(letters);
        groups
            .entry(outer.to_vec())
            .or_default()
            .push((Monomial::new(exponents), c.clone()));
    }
    groups
        .into_iter()
        .map(|(powers, terms)| {
            let c = Multi::new(k.count, poly.order(), terms).map_err(crate::polynomial_error)?;
            Ok((powers, c))
        })
        .collect()
}

/// A basis over the constants ℚ(letters) of all `λ` with
/// `Σ λᵢ vectors[i] = 0`. The letters are the variables from `first_letter`
/// on. Each pivot is inverted, and so recorded as a condition: where no
/// pivot vanishes the rank is the same and there is no further relation.
pub(super) fn constant_relations(
    k: &K<'_, '_>,
    first_letter: usize,
    vectors: &[Vec<F>],
) -> Result<Vec<Vec<F>>, Error> {
    if first_letter >= k.count {
        return Ok(relations(k, vectors)?
            .iter()
            .map(|relation| relation.iter().map(|c| k.rational(c)).collect())
            .collect());
    }
    let length = vectors.first().map_or(0, Vec::len);
    let mut rows = vec![Row::new(); vectors.len()];
    for j in 0..length {
        let column: Vec<&F> = vectors.iter().map(|v| &v[j]).collect();
        let cleared = over_common_denominator(k, &column)?;
        for (row, f) in rows.iter_mut().zip(cleared) {
            for (powers, c) in by_monomials(k, first_letter, &f.numerator)? {
                let c = k.polynomial_fraction(c, k.one().denominator)?;
                row.insert((j, powers), c);
            }
        }
    }
    let mut pivots = BTreeMap::<Place, (Row, Vec<F>)>::new();
    let mut found = Vec::new();
    for (i, mut row) in rows.into_iter().enumerate() {
        let mut image = vec![k.zero(); vectors.len()];
        image[i] = k.one();
        loop {
            k.check()?;
            let Some((key, lead)) = row.last_key_value() else {
                found.push(image);
                break;
            };
            let (key, lead) = (key.clone(), lead.clone());
            let Some((basis, coordinates)) = pivots.get(&key) else {
                // Scaled to 1, so the pivot is inverted once.
                let inverse = k.inverse(&lead)?;
                for value in row.values_mut() {
                    *value = k.multiply(value, &inverse)?;
                }
                for value in &mut image {
                    *value = k.multiply(value, &inverse)?;
                }
                pivots.insert(key, (row, image));
                break;
            };
            for (place, other) in basis {
                let change = k.multiply(other, &lead)?;
                let value = match row.get(place) {
                    Some(value) => k.subtract(value, &change)?,
                    None => k.negate(&change)?,
                };
                if k.is_zero(&value) {
                    row.remove(place);
                } else {
                    row.insert(place.clone(), value);
                }
            }
            for (value, other) in image.iter_mut().zip(coordinates) {
                *value = k.subtract(value, &k.multiply(other, &lead)?)?;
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
    let cleared = over_common_denominator(k, &column)?;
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
