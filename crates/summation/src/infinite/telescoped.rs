//! The limit of a telescoper: `Σ_{n≥m} f(n) = lim g(n) - g(m)`.
//!
//! The limit is taken term by term: a term whose bound tends to zero does,
//! and a rational function with a finite limit times sums that converge has
//! the product of the limits. What is left is a polynomial in the values of
//! the adjoined infinite sums, which are simpler than the one asked for.

use std::collections::BTreeMap;

use verin_kernel::Error;

use super::convergence::{Convergence, of_element};
use super::growth::bound;
use crate::difference_field::{Element, Telescoper, Tower};
use crate::field::{ConstantField, Field, Fraction};

/// `constant + Σ c Π H_i^eᵢ` with `H_i` the value of the adjoined sum `i`
/// from the start of the tower to infinity. Each of these converges.
#[derive(Clone, Debug, PartialEq)]
pub struct LimitValue<E> {
    pub constant: E,
    /// Exponents of the sums, not all zero, and the coefficient.
    pub terms: BTreeMap<Vec<u32>, E>,
}

/// The limit of `g(n)`, or `None` when it is not found this way.
pub fn limit<K: ConstantField>(
    tower: &Tower<'_, K>,
    g: &Element<K::Element>,
) -> Result<Option<LimitValue<K::Element>>, Error> {
    let f = tower.functions;
    let k = f.constants;
    let mut converges = Vec::with_capacity(tower.sums().len());
    for difference in tower.sums() {
        converges.push(matches!(
            of_element(tower, difference)?,
            Convergence::Absolute(_)
        ));
    }
    let mut value = LimitValue {
        constant: k.zero(),
        terms: BTreeMap::new(),
    };
    for part in g.single_terms() {
        if bound(tower, &part)?.is_some_and(|bound| bound.vanishes()) {
            continue;
        }
        let Some((key, coefficient)) = part.terms().next() else {
            continue;
        };
        let settled = key
            .sums
            .iter()
            .enumerate()
            .all(|(index, exponent)| *exponent == 0 || converges[index]);
        if !settled || key.sign || !key.products.is_empty() {
            return Ok(None);
        }
        let limit = match coefficient
            .numerator
            .degree_or_zero()
            .cmp(&coefficient.denominator.degree_or_zero())
        {
            std::cmp::Ordering::Less => continue,
            std::cmp::Ordering::Equal => coefficient.numerator.leading_coefficient(k),
            std::cmp::Ordering::Greater => return Ok(None),
        };
        if key.sums.is_empty() {
            value.constant = k.add(&value.constant, &limit)?;
        } else {
            value.terms.insert(key.sums.clone(), limit);
        }
    }
    Ok(Some(value))
}

/// A sum by telescoping: `f = Δg + rest`.
#[derive(Clone, Debug, PartialEq)]
pub struct TelescopedSum<E> {
    /// `g`.
    pub telescoper: Element<E>,
    /// `lim g - g(from)`.
    pub limit: LimitValue<E>,
    pub rest: Fraction<E>,
}

/// `Σ_{n≥from} f(n)` by a telescoper of `f` in the tower with the first
/// `level` sums, and a rational function whose sum is to be added; `None`
/// when there is no such telescoper or its limit is not found. Where the
/// sum of `f` converges, so does the other.
pub fn telescoped_sum<K: ConstantField>(
    tower: &Tower<'_, K>,
    level: usize,
    summand: &Element<K::Element>,
) -> Result<Option<TelescopedSum<K::Element>>, Error> {
    let k = tower.functions.constants;
    let (g, rest) = match tower.telescoper_in(level, summand)? {
        Telescoper::Found(g) => (g, tower.functions.zero()),
        Telescoper::Absent { .. } => match tower.reduce(level, summand)? {
            Some(reduction) => (reduction.telescoper, reduction.rest),
            None => return Ok(None),
        },
    };
    let Some(mut value) = limit(tower, &g)? else {
        return Ok(None);
    };
    value.constant = k.subtract(&value.constant, &tower.initial_value(&g)?)?;
    Ok(Some(TelescopedSum {
        telescoper: g,
        limit: value,
        rest,
    }))
}
