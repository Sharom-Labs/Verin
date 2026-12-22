//! Wide quotient normal forms with one denominator per coordinate vector.
//! Multiplying a reduction rule's tail and adding its columns needs one
//! denominator merge per column, not a rational GCD at every coordinate.

use std::collections::HashMap;
use std::rc::Rc;

use verin_arithmetic::Integer;
use verin_execution::Run;

use crate::PolynomialError;

use super::super::coefficients::{Coefficients, Integers};
use super::super::reduction::Element;
use super::super::sparse::{divides, product_into, quotient_into};
use super::{DEPTH_LIMIT, NORMAL_FORM_LIMIT};

struct Column {
    numerators: Vec<Integer>,
    denominator: Integer,
    // Populated before sharing a column in the normal-form cache. A
    // reduction may reuse the same sparse tail in many different shifts.
    support: Vec<usize>,
}

impl Column {
    fn unit(width: usize, index: Option<usize>) -> Self {
        let mut numerators = vec![Integer::ZERO; width];
        if let Some(index) = index {
            numerators[index] = Integer::ONE;
        }
        Self {
            numerators,
            denominator: Integer::ONE,
            support: index.into_iter().collect(),
        }
    }

    fn with_support(mut self) -> Self {
        self.support = self
            .numerators
            .iter()
            .enumerate()
            .filter_map(|(i, value)| (!value.is_zero()).then_some(i))
            .collect();
        self
    }

    fn add_scaled(
        &mut self,
        other: &Self,
        coefficient: &Integer,
        ring: &Integers<'_>,
    ) -> Result<(), PolynomialError> {
        let mut factor = coefficient.clone();
        let mut scale = None;
        if self.denominator != other.denominator {
            let gcd = self.denominator.gcd(&other.denominator, ring.run)?;
            let multiple = ring.divide_exact(&other.denominator, &gcd)?;
            factor.multiply_assign(&ring.divide_exact(&self.denominator, &gcd)?, ring.run)?;
            if multiple != Integer::ONE {
                self.denominator.multiply_assign(&multiple, ring.run)?;
                scale = Some(multiple);
            }
        }
        if let Some(scale) = &scale {
            for (out, value) in self.numerators.iter_mut().zip(&other.numerators) {
                if value.is_zero() {
                    if !out.is_zero() {
                        out.multiply_assign(scale, ring.run)?;
                    }
                } else {
                    *out = ring.scaled_sum_owned(Some(scale), out, &factor, value)?;
                }
            }
        } else {
            // If no rescaling is needed, zero coordinates are no-ops.
            for &index in &other.support {
                let out = &mut self.numerators[index];
                *out = ring.scaled_sum_owned(None, out, &factor, &other.numerators[index])?;
            }
        }
        Ok(())
    }

    fn make_primitive(&mut self, ring: &Integers<'_>) -> Result<(), PolynomialError> {
        let mut common = self.denominator.clone();
        for value in self.numerators.iter().filter(|value| !value.is_zero()) {
            if common == Integer::ONE {
                break;
            }
            common = common.gcd(value, ring.run)?;
        }
        if common != Integer::ONE {
            self.denominator = ring.divide_exact(&self.denominator, &common)?;
            ring.divide_contents(&mut self.numerators, &common)?;
        }
        Ok(())
    }
}

struct LastAction {
    columns: Vec<Vec<(usize, Integer)>>,
    denominator: Integer,
}

pub(super) struct Forms<'a> {
    source: &'a [Element<Integer>],
    positions: HashMap<Vec<u32>, usize>,
    cache: HashMap<Vec<u32>, Rc<Column>>,
    last_powers: Vec<Rc<Column>>,
    last_action: Option<LastAction>,
    run: &'a Run,
}

impl<'a> Forms<'a> {
    pub(super) fn new(
        source: &'a [Element<Integer>],
        positions: HashMap<Vec<u32>, usize>,
        run: &'a Run,
    ) -> Self {
        Self {
            source,
            positions,
            cache: HashMap::new(),
            last_powers: Vec::new(),
            last_action: None,
            run,
        }
    }

    pub(super) fn remember_last_axis(
        &mut self,
        powers: impl Iterator<Item = (Vec<Integer>, Integer)>,
        columns: impl Iterator<Item = Vec<Integer>>,
        denominator: Integer,
    ) {
        let columns: Vec<Vec<_>> = columns
            .map(|column| {
                column
                    .into_iter()
                    .enumerate()
                    .filter(|(_, coefficient)| !coefficient.is_zero())
                    .collect()
            })
            .collect();
        // A dense multiplication table is not necessarily cheaper than
        // reducing a new monomial by a short source rule.
        let n = self.positions.len();
        if columns.iter().map(Vec::len).sum::<usize>() <= n * n / 4 {
            self.last_action = Some(LastAction {
                columns,
                denominator,
            });
        }
        self.last_powers = powers
            .map(|(numerators, denominator)| {
                Rc::new(
                    Column {
                        numerators,
                        denominator,
                        support: Vec::new(),
                    }
                    .with_support(),
                )
            })
            .collect();
    }

    pub(super) fn integral(
        &mut self,
        key: &[u32],
    ) -> Result<Option<(Vec<Integer>, Integer)>, PolynomialError> {
        Ok(self
            .of(key, 0)?
            .map(|column| (column.numerators.clone(), column.denominator.clone())))
    }

    fn last_step(
        &self,
        key: &[u32],
        ring: &Integers<'_>,
    ) -> Result<Option<Column>, PolynomialError> {
        let Some(action) = &self.last_action else {
            return Ok(None);
        };
        let mut parent = key.to_vec();
        let exponent = parent.last_mut().expect("nonempty quotient monomial");
        if *exponent == 0 {
            return Ok(None);
        }
        *exponent -= 1;
        parent[0] -= 1;
        let dimension = self.positions.len();
        let mut out = Column::unit(dimension, None);
        if let Some(&index) = self.positions.get(&parent) {
            for (i, c) in &action.columns[index] {
                out.numerators[*i] = c.clone();
            }
            out.denominator = action.denominator.clone();
        } else if let Some(before) = self.cache.get(&parent) {
            let work = before
                .support
                .iter()
                .map(|&i| action.columns[i].len())
                .sum::<usize>();
            if work > 4 * dimension {
                return Ok(None);
            }
            for &i in &before.support {
                let factor = &before.numerators[i];
                for (j, c) in &action.columns[i] {
                    let slot = &mut out.numerators[*j];
                    *slot = ring.scaled_sum_owned(None, slot, factor, c)?;
                }
            }
            out.denominator = before.denominator.multiply(&action.denominator, ring.run)?;
        } else {
            return Ok(None);
        }
        out.make_primitive(ring)?;
        Ok(Some(out))
    }

    fn of(&mut self, key: &[u32], depth: usize) -> Result<Option<Rc<Column>>, PolynomialError> {
        let dimension = self.positions.len();
        if let Some(&index) = self.positions.get(key) {
            return Ok(Some(Rc::new(Column::unit(dimension, Some(index)))));
        }
        if !self.last_powers.is_empty()
            && key.last() == key.first()
            && let Some(column) = self.last_powers.get(key[0] as usize)
        {
            return Ok(Some(Rc::clone(column)));
        }
        if let Some(column) = self.cache.get(key) {
            return Ok(Some(Rc::clone(column)));
        }
        if depth >= DEPTH_LIMIT || self.cache.len() >= NORMAL_FORM_LIMIT {
            return Ok(None);
        }
        self.run.check()?;
        let ring = Integers { run: self.run };
        // Lex traversal visits a standard parent before its child. Apply
        // the exact multiplication table to that cached parent instead of
        // recursively expanding the source rules for the child from scratch.
        if depth == 0
            && let Some(column) = self.last_step(key, &ring)?
        {
            let column = Rc::new(column.with_support());
            self.cache.insert(key.to_vec(), Rc::clone(&column));
            return Ok(Some(column));
        }
        let g = &self
            .source
            .iter()
            .find(|g| divides(g.polynomial.leading(), key))
            .expect("staircase contains every standard monomial")
            .polynomial;
        let mut shift = Vec::with_capacity(key.len());
        quotient_into(key, g.leading(), &mut shift);
        let mut out = Column::unit(dimension, None);
        let mut next = vec![0; key.len()];
        for i in 1..g.len() {
            product_into(&shift, g.row(i), &mut next)?;
            let factor = g.coefficients[i].negate();
            if let Some(&position) = self.positions.get(&next) {
                let contribution = factor.multiply(&out.denominator, self.run)?;
                let at = &mut out.numerators[position];
                *at = std::mem::replace(at, Integer::ZERO).add_owned(contribution);
            } else {
                let Some(term) = self.of(&next, depth + 1)? else {
                    return Ok(None);
                };
                out.add_scaled(&term, &factor, &ring)?;
            }
        }
        // Source rows are primitive with positive leading coefficients;
        // apply this rule's common divisor only after adding its tail.
        debug_assert!(g.coefficients[0].signum() > 0);
        out.denominator
            .multiply_assign(&g.coefficients[0], self.run)?;
        out.make_primitive(&ring)?;
        let out = Rc::new(out.with_support());
        self.cache.insert(key.to_vec(), Rc::clone(&out));
        Ok(Some(out))
    }
}
