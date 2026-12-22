//! The normal forms FGLM needs, as a reduction program over the exact
//! source basis: which rule reduces each non-standard monomial and where
//! its shifted tail terms go. The program depends only on supports, so it
//! is built once and replayed with word arithmetic at every prime.

use std::collections::HashMap;

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use crate::PolynomialError;

use super::super::super::reduction::Element;
use super::super::super::sparse::{divides, product_into, quotient_into};
use super::super::super::lifting::word::Field;
use super::super::{DEPTH_LIMIT, NORMAL_FORM_LIMIT};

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

    /// The solutions modulo the prime of `K c = t^D` and `K a_i = x_i`,
    /// `K` the Krylov matrix of `1, t, …, t^{D-1}`, in the lift's row
    /// order; `None` when `K` is singular at this prime.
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
        let column = |target: Target, out: &mut Vec<u64>| {
            out.clear();
            match target {
                Target::Standard(k) => {
                    out.resize(d, 0);
                    out[k] = 1;
                }
                Target::Node(m) => out.extend_from_slice(&values[m * d..(m + 1) * d]),
            }
        };
        // Rows are the coordinates; columns t^0..t^{D-1}, then the right
        // sides t^D and x_1..x_{n-1}.
        let extra = 1 + self.variables.len();
        let columns = d + extra;
        let mut matrix = vec![0u64; d * columns];
        let mut power = vec![0u64; d];
        power[self.unit] = 1;
        let mut next = vec![0u128; d];
        for k in 0..=d {
            run.check()?;
            for (r, &v) in power.iter().enumerate() {
                matrix[r * columns + k] = v;
            }
            if k == d {
                break;
            }
            next.fill(0);
            for (j, &v) in power.iter().enumerate() {
                if v == 0 {
                    continue;
                }
                match self.multiply[j] {
                    Target::Standard(i) => next[i] += u128::from(v),
                    Target::Node(m) => {
                        let column = &values[m * d..(m + 1) * d];
                        for (out, &c) in next.iter_mut().zip(column) {
                            *out += u128::from(c * v);
                        }
                    }
                }
            }
            for (o, &a) in power.iter_mut().zip(&next) {
                *o = field.reduce_wide(a);
            }
        }
        let mut buffer = Vec::with_capacity(d);
        for (i, &target) in self.variables.iter().enumerate() {
            column(target, &mut buffer);
            for (r, &v) in buffer.iter().enumerate() {
                matrix[r * columns + d + 1 + i] = v;
            }
        }
        if !solve(&mut matrix, d, columns, modulus, run)? {
            return Ok(None);
        }
        // After elimination row r holds x_r for every right side.
        let mut image = Vec::with_capacity(extra * d);
        for side in 0..extra {
            for r in 0..d {
                image.push(matrix[r * columns + d + side]);
            }
        }
        Ok(Some(image))
    }
}

/// Gauss–Jordan elimination of the first `d` columns in place; `false`
/// when they are singular.
fn solve(
    matrix: &mut [u64],
    d: usize,
    columns: usize,
    modulus: Modulus,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let p = modulus.value();
    let field = Field::new(p);
    for k in 0..d {
        run.check()?;
        let Some(pivot) = (k..d).find(|&r| matrix[r * columns + k] != 0) else {
            return Ok(false);
        };
        if pivot != k {
            for c in k..columns {
                matrix.swap(pivot * columns + c, k * columns + c);
            }
        }
        let inverse = modulus
            .inverse(matrix[k * columns + k])
            .expect("nonzero pivot");
        for c in k..columns {
            let at = k * columns + c;
            matrix[at] = modulus.multiply(matrix[at], inverse);
        }
        let (before, rest) = matrix.split_at_mut(k * columns);
        let (row, after) = rest.split_at_mut(columns);
        let row = &row[k..];
        for other in before
            .chunks_exact_mut(columns)
            .chain(after.chunks_exact_mut(columns))
        {
            let factor = other[k];
            if factor == 0 {
                continue;
            }
            let factor = p - factor;
            for (out, &v) in other[k..].iter_mut().zip(row) {
                *out = field.reduce(*out + factor * v);
            }
        }
    }
    Ok(true)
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
