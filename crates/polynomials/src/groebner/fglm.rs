//! Change of order for a small finite quotient over Q (FGLM). Standard
//! monomials of the known basis are coordinates. Enumerate monomials in the
//! target order, keeping the first independent images. A dependency gives a
//! monic relation in the ideal; no multiple of its leader is visited again.

use std::collections::{BTreeSet, HashMap};

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use crate::{Monomial, MonomialOrder, PolynomialError};

use super::reduction::Element;
use super::sparse::Sparse;
use super::{convert, is_zero_dimensional};

// Bound the dense linear algebra and the temporary normal-form table, not the
// size or shape of the input. Larger quotients use direct Buchberger.
const DIMENSION_LIMIT: usize = 64;
const NORMAL_FORM_LIMIT: usize = 8192;
const DEPTH_LIMIT: usize = 256;

pub(super) type Basis = Vec<Sparse<Integer>>;
pub(super) type Row = Vec<Rational>;

pub(super) fn lex_basis(
    source: &[Element<Integer>],
    width: usize,
    run: &Run,
) -> Result<Option<Basis>, PolynomialError> {
    if source.len() == 1 && source[0].polynomial.is_constant() {
        return Ok(Some(vec![source[0].polynomial.clone()]));
    }
    let variables = width - 1;
    let leaders: Vec<_> = source
        .iter()
        .map(|g| Monomial::from_slice(&g.polynomial.leading()[1..]))
        .collect();
    if !is_zero_dimensional(&leaders) {
        return Ok(None);
    }
    let mut unit = vec![0; width];
    let mut staircase = vec![unit.clone()];
    let mut positions = HashMap::from([(unit.clone(), 0)]);
    let mut index = 0;
    while index < staircase.len() {
        run.check()?;
        let row = staircase[index].clone();
        for next in children(&row)? {
            if !source
                .iter()
                .any(|g| super::sparse::divides(g.polynomial.leading(), &next))
                && !positions.contains_key(&next)
            {
                if staircase.len() == DIMENSION_LIMIT {
                    return Ok(None);
                }
                positions.insert(next.clone(), staircase.len());
                staircase.push(next);
            }
        }
        index += 1;
    }
    let relations = source
        .iter()
        .map(|g| {
            convert::monic(
                &g.polynomial,
                MonomialOrder::GradedReverseLexicographic,
                run,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let rules = relations
        .iter()
        .map(convert::from_rational)
        .collect::<Result<_, _>>()?;
    let dimension = positions.len();
    let mut forms = NormalForms {
        rules,
        positions,
        cache: HashMap::new(),
        run,
    };

    if let Some(result) = super::shape::basis(&mut forms, &staircase, width, run)? {
        return Ok(Some(result));
    }

    // The queue keys omit total degree so their order is lexicographic.
    let mut queue = BTreeSet::from([vec![0; variables]]);
    let mut standard = Vec::with_capacity(dimension);
    let mut pivots: Vec<Pivot> = Vec::with_capacity(dimension);
    let mut result: Basis = Vec::new();
    while let Some(exponents) = queue.pop_first() {
        run.check()?;
        unit[1..].copy_from_slice(&exponents);
        unit[0] = exponents
            .iter()
            .try_fold(0_u32, |a, &b| a.checked_add(b))
            .ok_or(PolynomialError::ExponentOverflow)?;
        if result
            .iter()
            .any(|g| super::sparse::divides(g.leading(), &unit))
        {
            continue;
        }
        let Some(mut row) = forms.of(&unit, 0)? else {
            return Ok(None);
        };
        let mut combination = vec![Rational::ZERO; standard.len() + 1];
        combination[standard.len()] = Rational::ONE;
        for pivot in &pivots {
            let factor = row[pivot.column].clone();
            subtract_multiple(&mut row, &pivot.row, &factor, run)?;
            subtract_multiple(&mut combination, &pivot.combination, &factor, run)?;
        }
        if let Some(column) = row.iter().position(|c| !c.is_zero()) {
            let value = row[column].clone();
            for c in row.iter_mut().chain(&mut combination) {
                if !c.is_zero() {
                    *c = c.divide(&value, run)?;
                }
            }
            pivots.push(Pivot {
                column,
                row,
                combination,
            });
            for next in children(&unit)? {
                queue.insert(next[1..].to_vec());
            }
            standard.push(unit.clone());
        } else {
            let mut relation = Sparse::with_capacity(width, combination.len());
            relation.push(&unit, Rational::ONE);
            for (m, c) in standard.iter().zip(combination).rev() {
                if !c.is_zero() {
                    relation.push(m, c);
                }
            }
            result.push(convert::cleared(&relation, run)?);
        }
    }
    result.reverse();
    Ok(Some(result))
}

fn children(row: &[u32]) -> Result<impl Iterator<Item = Vec<u32>> + '_, PolynomialError> {
    let degree = row[0]
        .checked_add(1)
        .ok_or(PolynomialError::ExponentOverflow)?;
    Ok((1..row.len()).map(move |i| {
        let mut next = row.to_vec();
        next[0] = degree;
        next[i] += 1; // Each exponent is at most the total degree.
        next
    }))
}

struct Pivot {
    column: usize,
    row: Row,
    combination: Row,
}

fn subtract_multiple(
    result: &mut Row,
    row: &Row,
    factor: &Rational,
    run: &Run,
) -> Result<(), PolynomialError> {
    if !factor.is_zero() {
        for (out, value) in result.iter_mut().zip(row) {
            if !value.is_zero() {
                *out = out.subtract(&factor.multiply(value, run)?, run)?;
            }
        }
    }
    Ok(())
}

pub(super) struct NormalForms<'a> {
    rules: Vec<Sparse<Rational>>,
    positions: HashMap<Vec<u32>, usize>,
    cache: HashMap<Vec<u32>, Row>,
    run: &'a Run,
}

impl NormalForms<'_> {
    pub(super) fn of(&mut self, key: &[u32], depth: usize) -> Result<Option<Row>, PolynomialError> {
        if let Some(&at) = self.positions.get(key) {
            let mut v = vec![Rational::ZERO; self.positions.len()];
            v[at] = Rational::ONE;
            return Ok(Some(v));
        }
        if let Some(row) = self.cache.get(key) {
            return Ok(Some(row.clone()));
        }
        if depth >= DEPTH_LIMIT || self.cache.len() >= NORMAL_FORM_LIMIT {
            return Ok(None);
        }
        self.run.check()?;
        let g = self
            .rules
            .iter()
            .position(|g| super::sparse::divides(g.leading(), key))
            .expect("staircase contains every standard monomial");
        let mut shift = Vec::new();
        super::sparse::quotient_into(key, self.rules[g].leading(), &mut shift);
        let mut out = vec![Rational::ZERO; self.positions.len()];
        let mut next = vec![0; key.len()];
        for i in 1..self.rules[g].len() {
            super::sparse::product_into(&shift, self.rules[g].row(i), &mut next)?;
            let Some(term) = self.of(&next, depth + 1)? else {
                return Ok(None);
            };
            subtract_multiple(&mut out, &term, &self.rules[g].coefficients[i], self.run)?;
        }
        self.cache.insert(key.to_vec(), out.clone());
        Ok(Some(out))
    }
}
