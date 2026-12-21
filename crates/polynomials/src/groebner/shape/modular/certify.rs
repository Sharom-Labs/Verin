//! Certify the compact coordinates before using their translates as exact
//! congruences. Reduce a single sparse residual per coordinate, using the
//! already-known graded basis.

use std::collections::HashMap;

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::{Column, lcm, quotient};
use crate::groebner::{
    coefficients::Integers,
    reduction::{Divisor, Divisors, Element, reduce},
    sparse::{Sparse, compare, mask},
};
use crate::{MonomialOrder, PolynomialError};

pub(super) fn weighted(
    compact: &[Column],
    powers: &[Column],
    staircase: &[Vec<u32>],
    source: &[Element<Integer>],
    run: &Run,
) -> Result<bool, PolynomialError> {
    let n = staircase.len();
    let f = &compact[0];
    let mut derivative = Vec::with_capacity(n);
    for (i, coefficient) in f.numerators[1..].iter().enumerate() {
        derivative.push(
            coefficient
                .clone()
                .negate()
                .multiply(&Integer::from_u64(i as u64 + 1), run)?,
        );
    }
    derivative.push(f.denominator.multiply(&Integer::from_u64(n as u64), run)?);
    let den = powers[..n]
        .iter()
        .try_fold(Integer::ONE, |d, p| lcm(&d, &p.denominator, run))?;
    let powers = powers[..n]
        .iter()
        .map(|p| {
            let scale = quotient(&den, &p.denominator, run)?;
            p.numerators
                .iter()
                .map(|x| Ok(x.multiply(&scale, run)?))
                .collect::<Result<Vec<_>, PolynomialError>>()
        })
        .collect::<Result<Vec<_>, _>>()?;
    let values = linear_combination(&powers, &derivative, n, run)?;
    let list: Vec<_> = source
        .iter()
        .enumerate()
        .map(|(element, g)| Divisor {
            element,
            mask: mask(g.polynomial.leading()),
        })
        .collect();
    let ring = Integers { run };
    let order = MonomialOrder::GradedReverseLexicographic;
    for (i, coordinate) in compact[1..].iter().enumerate() {
        let lhs = linear_combination(&powers, &coordinate.numerators, n, run)?;
        let mut terms = HashMap::with_capacity(2 * n);
        for ((row, a), b) in staircase.iter().zip(lhs).zip(&values) {
            if !a.is_zero() {
                add(&mut terms, row.clone(), a.multiply(&f.denominator, run)?);
            }
            if !b.is_zero() {
                let mut r = row.clone();
                r[0] = r[0]
                    .checked_add(1)
                    .ok_or(PolynomialError::ExponentOverflow)?;
                r[i + 1] += 1;
                add(
                    &mut terms,
                    r,
                    b.multiply(&coordinate.denominator, run)?.negate(),
                );
            }
        }
        let mut terms: Vec<_> = terms.into_iter().filter(|(_, a)| !a.is_zero()).collect();
        terms.sort_unstable_by(|(a, _), (b, _)| compare(order, b, a));
        let mut polynomial = Sparse::with_capacity(staircase[0].len(), terms.len());
        for (r, c) in terms {
            polynomial.push(&r, c);
        }
        let element = Element {
            polynomial,
            cofactors: Vec::new(),
            sugar: 0,
        };
        if !reduce(
            &ring,
            order,
            element,
            0,
            &Divisors {
                elements: source,
                list: &list,
            },
            None,
        )?
        .polynomial
        .is_zero()
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn add(terms: &mut HashMap<Vec<u32>, Integer>, row: Vec<u32>, c: Integer) {
    let at = terms.entry(row).or_insert(Integer::ZERO);
    *at = std::mem::replace(at, Integer::ZERO).add_owned(c);
}

fn linear_combination(
    columns: &[Vec<Integer>],
    factors: &[Integer],
    n: usize,
    run: &Run,
) -> Result<Vec<Integer>, PolynomialError> {
    let mut result = vec![Integer::ZERO; n];
    for (col, s) in columns.iter().zip(factors) {
        run.check()?;
        if s.is_zero() {
            continue;
        }
        for (a, b) in result.iter_mut().zip(col) {
            if !b.is_zero() {
                *a = std::mem::replace(a, Integer::ZERO).add_owned(b.multiply(s, run)?);
            }
        }
    }
    Ok(result)
}
