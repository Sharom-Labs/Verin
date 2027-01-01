//! The normal forms FGLM needs, as a reduction program over the exact
//! source basis: which rule reduces each non-standard monomial and where
//! its shifted tail terms go. The program depends only on supports, so it
//! is built once and replayed with word arithmetic at every prime.

use std::collections::HashMap;

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use crate::PolynomialError;

use super::super::super::lifting::word::Field;
use super::super::super::reduction::Element;
use super::super::super::sparse::{divides, product_into, quotient_into};
use super::super::{DEPTH_LIMIT, NORMAL_FORM_LIMIT};
use super::sparse::{self, Column};

#[derive(Clone, Copy)]
enum Target {
    Standard(usize),
    Node(usize),
}

struct Node {
    rule: usize,
    /// `(term index in the rule, where the shifted term reduces)`.
    tail: Vec<(usize, Target)>,
}

pub(super) struct Program {
    dimension: usize,
    /// Nodes in dependency order: every tail node precedes its user.
    nodes: Vec<Node>,
    /// The normal form of `t·s` for each standard monomial `s`.
    multiply: Vec<Target>,
    /// The normal forms of `x_1, …, x_{n-1}`.
    variables: Vec<Target>,
    unit: usize,
}

impl Program {
    pub(super) fn new(
        source: &[Element<Integer>],
        positions: &HashMap<Vec<u32>, usize>,
        width: usize,
        run: &Run,
    ) -> Result<Option<Self>, PolynomialError> {
        let dimension = positions.len();
        let mut standard = vec![Vec::new(); dimension];
        for (monomial, &index) in positions {
            standard[index] = monomial.clone();
        }
        let mut builder = Builder {
            source,
            positions,
            memo: HashMap::new(),
            nodes: Vec::new(),
            run,
        };
        let mut multiply = Vec::with_capacity(dimension);
        let mut next = vec![0; width];
        for s in &standard {
            next.copy_from_slice(s);
            next[0] = next[0]
                .checked_add(1)
                .ok_or(PolynomialError::ExponentOverflow)?;
            next[width - 1] += 1;
            let Some(target) = builder.target(&next, 0)? else {
                return Ok(None);
            };
            multiply.push(target);
        }
        let mut variables = Vec::with_capacity(width - 2);
        for i in 1..width - 1 {
            let mut variable = vec![0; width];
            variable[0] = 1;
            variable[i] = 1;
            let Some(target) = builder.target(&variable, 0)? else {
                return Ok(None);
            };
            variables.push(target);
        }
        let Some(&unit) = positions.get(&vec![0; width]) else {
            return Ok(None);
        };
        Ok(Some(Self {
            dimension,
            nodes: builder.nodes,
            multiply,
            variables,
            unit,
        }))
    }

    /// The coordinates modulo the prime of `t^D` and of each `x_i` for the
    /// basis `1, t, …, t^{D-1}`, in the lift's row order; `None` when these
    /// powers are dependent at this prime.
    pub(super) fn image(
        &self,
        source: &[Element<Integer>],
        modulus: Modulus,
        run: &Run,
    ) -> Result<Option<Vec<u64>>, PolynomialError> {
        let p = modulus.value();
        let field = Field::new(p);
        let d = self.dimension;
        // Each rule made monic and negated: x^lead = Σ rules[i] x^tail_i.
        let rules: Vec<Vec<u64>> = source
            .iter()
            .map(|g| {
                let c = &g.polynomial.coefficients;
                let inverse = modulus
                    .inverse(remainder_u64(&c[0], p))
                    .expect("leading coefficient is a unit");
                c.iter()
                    .map(|x| modulus.negate(modulus.multiply(remainder_u64(x, p), inverse)))
                    .collect()
            })
            .collect();
        let mut values = vec![0u64; self.nodes.len() * d];
        let mut accumulator = vec![0u128; d];
        for (index, node) in self.nodes.iter().enumerate() {
            run.check()?;
            accumulator.fill(0);
            let rule = &rules[node.rule];
            for &(term, target) in &node.tail {
                let factor = rule[term];
                match target {
                    Target::Standard(k) => accumulator[k] += u128::from(factor),
                    Target::Node(m) => {
                        let column = &values[m * d..(m + 1) * d];
                        for (out, &v) in accumulator.iter_mut().zip(column) {
                            *out += u128::from(factor * v);
                        }
                    }
                }
            }
            let out = &mut values[index * d..(index + 1) * d];
            for (o, &a) in out.iter_mut().zip(&accumulator) {
                *o = field.reduce_wide(a);
            }
        }
        let column = |&target: &Target| -> Column {
            match target {
                Target::Standard(k) => vec![(k, 1)],
                Target::Node(m) => {
                    let entries = values[m * d..(m + 1) * d].iter().copied().enumerate();
                    entries.filter(|(_, value)| *value != 0).collect()
                }
            }
        };
        let multiply: Vec<Column> = self.multiply.iter().map(column).collect();
        let variables: Vec<Column> = self.variables.iter().map(column).collect();
        sparse::image(&multiply, &variables, self.unit, modulus, run)
    }
}

struct Builder<'a> {
    source: &'a [Element<Integer>],
    positions: &'a HashMap<Vec<u32>, usize>,
    memo: HashMap<Vec<u32>, usize>,
    nodes: Vec<Node>,
    run: &'a Run,
}

impl Builder<'_> {
    fn target(&mut self, key: &[u32], depth: usize) -> Result<Option<Target>, PolynomialError> {
        if let Some(&index) = self.positions.get(key) {
            return Ok(Some(Target::Standard(index)));
        }
        if let Some(&node) = self.memo.get(key) {
            return Ok(Some(Target::Node(node)));
        }
        if depth >= DEPTH_LIMIT || self.nodes.len() >= NORMAL_FORM_LIMIT {
            return Ok(None);
        }
        self.run.check()?;
        let rule = self
            .source
            .iter()
            .position(|g| divides(g.polynomial.leading(), key))
            .expect("staircase contains every standard monomial");
        let g = &self.source[rule].polynomial;
        let mut shift = Vec::with_capacity(key.len());
        quotient_into(key, g.leading(), &mut shift);
        let mut tail = Vec::with_capacity(g.len() - 1);
        let mut next = vec![0; key.len()];
        for i in 1..g.len() {
            product_into(&shift, g.row(i), &mut next)?;
            let Some(target) = self.target(&next, depth + 1)? else {
                return Ok(None);
            };
            tail.push((i, target));
        }
        let index = self.nodes.len();
        self.nodes.push(Node { rule, tail });
        self.memo.insert(key.to_vec(), index);
        Ok(Some(Target::Node(index)))
    }
}
