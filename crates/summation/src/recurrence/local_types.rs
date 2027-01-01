//! What a recurrence allows a hypergeometric solution to be at each of its
//! singularities, and at infinity.
//!
//! Let `y(n+1) = r(n) y(n)` solve the recurrence. In a class `α + ℤ`, the
//! exponents of the factors `n - α - j` of `r` add up to a number that
//! multiplying `y` with a rational function does not change. Put
//! `n = α + ε + j`: that number is how much the order of `y` in `ε` grows
//! from the far left to the far right of the class. Every solution there is
//! carried through the singular indices by a product `M(ε)` of companion
//! matrices, so the growth is between the least order of an entry of `M`
//! and minus the least order of an entry of `M⁻¹`.
//!
//! At infinity `r = c nᵛ (1 + d/n + …)`, and the leading coefficients of
//! the recurrence leave finitely many `(v, c)`, with one `d` for each
//! simple `c`.
//!
//! M. van Hoeij, Finite singularities and hypergeometric solutions of
//! linear recurrence equations, J. Pure Appl. Algebra 139 (1999), 109-131.

use verin_kernel::Error;

use super::Recurrence;
use crate::field::{ConstantField, ExtensionField, Field, Fraction};
use crate::polynomial::{self, Polynomial};
use crate::sequence::lift;
use crate::shift::{distance, orbits};

/// The longest class of singular indices that is passed.
const SPAN: i64 = 512;

/// The possible growth at the classes of the roots of `factor`.
#[derive(Clone, Debug, PartialEq)]
pub struct LocalType<E> {
    /// Monic and irreducible; the other factors of the class are shifts.
    pub factor: Polynomial<E>,
    pub low: i64,
    pub high: i64,
}

/// `r = c nᵛ (1 + d/n + …)` for the roots `c` of `modulus`.
#[derive(Clone, Debug, PartialEq)]
pub struct AtInfinity<E> {
    /// `v`.
    pub power: i64,
    pub modulus: Polynomial<E>,
    /// `d` as a polynomial in `c`, or `None` where `c` is a multiple root
    /// and more terms would be needed.
    pub next: Option<Polynomial<E>>,
}

/// The classes of singularities, or `None` when one is too long. `a₀` and
/// `aᵣ` are not zero. Order zero has no solution and no types.
pub fn local_types<K: ConstantField>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
) -> Result<Option<Vec<LocalType<K::Element>>>, Error> {
    if recurrence.order() == 0 {
        return Ok(Some(Vec::new()));
    }
    let one = Polynomial::constant(k, k.one());
    let ends = [&recurrence.coefficients()[0], recurrence.leading()].map(|a| Fraction {
        numerator: a.clone(),
        denominator: one.clone(),
    });
    let classes = orbits(k, &[&ends[0], &ends[1]])?.representatives;
    let mut factors = Vec::new();
    for end in &ends {
        factors.extend(k.factor(&end.numerator)?);
    }
    let mut found = Vec::with_capacity(classes.len());
    for factor in classes {
        k.check()?;
        // p(n) = factor(n + h) vanishes at α - h.
        let mut indices = Vec::new();
        for (p, _) in &factors {
            if let Some(h) = distance(k, p, &factor)? {
                indices.push(-h);
            }
        }
        let (Some(&first), Some(&last)) = (indices.iter().min(), indices.iter().max()) else {
            return Err(crate::internal("a class without a singularity"));
        };
        if last.checked_sub(first).is_none_or(|span| span > SPAN) {
            return Ok(None);
        }
        let (low, high) = growth(k, recurrence, &factor, first, last)?;
        found.push(LocalType { factor, low, high });
    }
    Ok(Some(found))
}

/// Power series in `ε`, up to a fixed order.
type Series<E> = Polynomial<Polynomial<E>>;

fn truncated<K: Field>(
    k: &ExtensionField<'_, K>,
    p: &Series<K::Element>,
    terms: usize,
) -> Series<K::Element> {
    let kept = p.coefficients().iter().take(terms).cloned().collect();
    Polynomial::new(k, kept)
}

fn order<E>(p: &Series<E>) -> Option<usize>
where
    E: Clone + PartialEq + std::fmt::Debug,
{
    p.coefficients().iter().position(|c| !c.is_zero())
}

/// Bounds for the growth at the class of `α`, the root of `factor`, with
/// singular indices from `α + first` to `α + last`.
fn growth<K: ConstantField>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
    factor: &Polynomial<K::Element>,
    first: i64,
    last: i64,
) -> Result<(i64, i64), Error> {
    let extension = ExtensionField::new(k, factor)?;
    let alpha = extension.generator()?;
    let size = recurrence.order();
    let mut lifted = Vec::with_capacity(size + 1);
    for a in recurrence.coefficients() {
        lifted.push(lift(k, &extension, a)?);
    }
    // The coefficients at α + j + ε for each j.
    let mut places = Vec::new();
    let (mut first_order, mut last_order) = (0, 0);
    for j in first..=last {
        k.check()?;
        let at = extension.add(&alpha, &extension.integer(j)?)?;
        let mut row = Vec::with_capacity(size + 1);
        for a in &lifted {
            row.push(polynomial::translate(&extension, a, &at)?);
        }
        let (Some(own_first), Some(own_last)) = (order(&row[0]), order(&row[size])) else {
            return Err(crate::internal("an outer coefficient is zero"));
        };
        first_order += own_first;
        last_order += own_last;
        places.push(row);
    }
    // The determinant of the product has a known order, and the least order
    // of an entry is at most its r-th part: no more terms are needed.
    let forward_terms = ((size - 1) * last_order + first_order) / size + 1;
    let backward_terms = ((size - 1) * first_order + last_order) / size + 1;

    // aᵣ times the companion matrix: (y(m), …) to (y(m+1), …).
    let mut matrix = identity(&extension, size);
    for row in &places {
        k.check()?;
        let mut next = Vec::with_capacity(size);
        for line in &matrix[1..] {
            next.push(scaled(&extension, line, &row[size], forward_terms)?);
        }
        next.push(combined(&extension, &matrix, &row[..size], forward_terms)?);
        matrix = next;
    }
    let low = least_order(&matrix)? as i64 - last_order as i64;

    // a₀ times its inverse: (y(m+1), …) to (y(m), …).
    let mut matrix = identity(&extension, size);
    for row in places.iter().rev() {
        k.check()?;
        let mut next = Vec::with_capacity(size);
        next.push(combined(&extension, &matrix, &row[1..], backward_terms)?);
        for line in &matrix[..size - 1] {
            next.push(scaled(&extension, line, &row[0], backward_terms)?);
        }
        matrix = next;
    }
    let high = first_order as i64 - least_order(&matrix)? as i64;
    Ok((low, high))
}

type Matrix<E> = Vec<Vec<Series<E>>>;

fn identity<K: Field>(k: &ExtensionField<'_, K>, size: usize) -> Matrix<K::Element> {
    (0..size)
        .map(|row| {
            (0..size)
                .map(|column| {
                    if row == column {
                        Polynomial::constant(k, k.one())
                    } else {
                        Polynomial::zero()
                    }
                })
                .collect()
        })
        .collect()
}

fn scaled<K: Field>(
    k: &ExtensionField<'_, K>,
    line: &[Series<K::Element>],
    by: &Series<K::Element>,
    terms: usize,
) -> Result<Vec<Series<K::Element>>, Error> {
    let by = truncated(k, by, terms);
    line.iter()
        .map(|entry| Ok(truncated(k, &polynomial::multiply(k, entry, &by)?, terms)))
        .collect()
}

/// `-Σ cᵢ lineᵢ`.
fn combined<K: Field>(
    k: &ExtensionField<'_, K>,
    lines: &[Vec<Series<K::Element>>],
    by: &[Series<K::Element>],
    terms: usize,
) -> Result<Vec<Series<K::Element>>, Error> {
    let mut sum = vec![Polynomial::zero(); lines.len()];
    for (line, c) in lines.iter().zip(by) {
        let part = scaled(k, line, c, terms)?;
        for (slot, entry) in sum.iter_mut().zip(&part) {
            *slot = polynomial::subtract(k, slot, entry)?;
        }
    }
    Ok(sum)
}

fn least_order<E>(matrix: &[Vec<Series<E>>]) -> Result<usize, Error>
where
    E: Clone + PartialEq + std::fmt::Debug,
{
    matrix
        .iter()
        .flatten()
        .filter_map(order)
        .min()
        .ok_or_else(|| crate::internal("too few terms of a companion matrix"))
}

/// Every possible leading term at infinity.
pub fn at_infinity<K: ConstantField>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
) -> Result<Vec<AtInfinity<K::Element>>, Error> {
    let coefficients = recurrence.coefficients();
    let degrees: Vec<Option<i64>> = coefficients
        .iter()
        .map(|a| a.degree().map(|degree| degree as i64))
        .collect();
    let top = |power: i64| {
        degrees
            .iter()
            .enumerate()
            .filter_map(|(i, degree)| degree.map(|degree| degree + i as i64 * power))
            .max()
    };
    // Two terms of the same largest degree, or nothing cancels.
    let mut powers = Vec::new();
    for (i, left) in degrees.iter().enumerate() {
        for (j, right) in degrees.iter().enumerate().skip(i + 1) {
            let (Some(left), Some(right)) = (left, right) else {
                continue;
            };
            let run = (j - i) as i64;
            if (left - right) % run != 0 {
                continue;
            }
            let power = (left - right) / run;
            if top(power) == Some(left + i as i64 * power) && !powers.contains(&power) {
                powers.push(power);
            }
        }
    }
    let mut found = Vec::new();
    for power in powers {
        k.check()?;
        let Some(top) = top(power) else {
            continue;
        };
        // The coefficient of n^(top - below) in aᵢ(n) n^(iv).
        let part = |i: usize, below: i64| {
            usize::try_from(top - below - i as i64 * power)
                .map_or_else(|_| k.zero(), |at| coefficients[i].coefficient(k, at))
        };
        let size = coefficients.len();
        let leading = Polynomial::new(k, (0..size).map(|i| part(i, 0)).collect());
        // Σᵢ cⁱ (aᵢ' + lᵢ (i d + v i(i-1)/2)) = 0 is the next coefficient.
        let mut rest = Vec::with_capacity(size);
        let mut slope = Vec::with_capacity(size);
        for i in 0..size {
            let index = i as i64;
            let turn = k.integer(power.saturating_mul(index * (index - 1) / 2))?;
            rest.push(k.add(&part(i, 1), &k.multiply(&part(i, 0), &turn)?)?);
            slope.push(k.multiply(&part(i, 0), &k.integer(index)?)?);
        }
        let (rest, slope) = (Polynomial::new(k, rest), Polynomial::new(k, slope));
        for (modulus, _) in k.factor(&leading)? {
            if modulus.degree() == Some(1) && k.is_zero(&modulus.coefficient(k, 0)) {
                continue;
            }
            let extension = ExtensionField::new(k, &modulus)?;
            let at = |p: &Polynomial<K::Element>| {
                polynomial::divide_with_remainder(k, p, &extension.modulus).map(|found| found.1)
            };
            let slope = at(&slope)?;
            let next = if slope.is_zero() {
                None
            } else {
                Some(extension.negate(&extension.divide(&at(&rest)?, &slope)?)?)
            };
            found.push(AtInfinity {
                power,
                modulus,
                next,
            });
        }
    }
    Ok(found)
}
