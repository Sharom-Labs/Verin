//! Numbering a rule's placeholders so that rules equal up to renaming are
//! the same node.
//!
//! Placeholders are numbered by first occurrence in the pattern. Inside a
//! commutative call the order of the arguments depends on the names, so the
//! walk visits them in the order of their *erased* forms (every placeholder
//! renamed to one common slot), which no name affects. Arguments whose
//! erased forms tie (as in `a * b`) can be visited in any order: each order
//! gives a candidate numbering, the rule is built for each, and the least
//! in canonical order wins. Candidates are capped at [`CANDIDATE_LIMIT`];
//! past it, rules with very many interchangeable placeholders can differ
//! by renaming (never in meaning).

use std::collections::HashMap;

use cedar_kernel::{Commutativity, Ctx, Error, Expr, FactBits, NodeView};

use crate::functions::Functions;
use crate::variable;

pub(crate) const CANDIDATE_LIMIT: usize = 720;

pub(crate) struct Numbering<'c, 'w> {
    ctx: &'c Ctx<'w>,
    functions: Functions,
    erased: HashMap<Expr, Expr>,
    slot_zero: Expr,
}

/// A candidate: placeholder names in numbering order.
pub(crate) type Order = Vec<Expr>;

impl<'c, 'w> Numbering<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>, functions: Functions) -> Result<Self, Error> {
        Ok(Numbering {
            ctx,
            functions,
            erased: HashMap::new(),
            slot_zero: ctx.slot(0)?,
        })
    }

    /// The candidate numberings of the placeholders in `pattern`.
    pub(crate) fn candidates(&mut self, pattern: Expr) -> Result<Vec<Order>, Error> {
        self.orders(pattern)
    }

    fn erase(&mut self, e: Expr) -> Result<Expr, Error> {
        if let Some(&done) = self.erased.get(&e) {
            return Ok(done);
        }
        let ctx = self.ctx;
        let functions = self.functions;
        let slot = self.slot_zero;
        let result =
            crate::substitute::replace_placeholders(
                ctx,
                functions,
                e,
                &mut |p| match variable::read(ctx, functions, p) {
                    Some(placeholder) => placeholder.renamed(ctx, functions, slot).map(Some),
                    None => Ok(None),
                },
            )?;
        self.erased.insert(e, result);
        Ok(result)
    }

    fn orders(&mut self, e: Expr) -> Result<Vec<Order>, Error> {
        let ctx = self.ctx;
        if !ctx.facts(e)?.bits.contains(FactBits::HAS_PATTERN_VARIABLE) {
            return Ok(vec![Vec::new()]);
        }
        if let Some(placeholder) = variable::read(ctx, self.functions, e) {
            return Ok(vec![vec![placeholder.name]]);
        }
        let mut result = vec![Vec::new()];
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                let commutative = ctx
                    .registry()
                    .function_descriptor(function)
                    .is_some_and(|d| d.properties.commutativity != Commutativity::Never);
                if !commutative {
                    for &argument in arguments {
                        result = product(result, self.orders(argument)?);
                    }
                    return Ok(result);
                }
                let mut keyed = Vec::with_capacity(arguments.len());
                for &argument in arguments {
                    keyed.push((self.erase(argument)?, argument));
                }
                keyed.sort_by(|a, b| ctx.compare(a.0, b.0));
                let mut start = 0;
                while start < keyed.len() {
                    let mut end = start + 1;
                    while end < keyed.len() && keyed[end].0 == keyed[start].0 {
                        end += 1;
                    }
                    let group: Vec<Expr> = keyed[start..end].iter().map(|k| k.1).collect();
                    result = product(result, self.group_orders(&group)?);
                    start = end;
                }
            }
            NodeView::Apply { head, arguments } => {
                result = product(result, self.orders(head)?);
                for &argument in arguments {
                    result = product(result, self.orders(argument)?);
                }
            }
            NodeView::Guarded { value, conditions } => {
                result = product(result, self.orders(value)?);
                for &condition in conditions {
                    result = product(result, self.orders(condition)?);
                }
            }
            NodeView::Lambda { body, .. } => result = self.orders(body)?,
            _ => {}
        }
        Ok(result)
    }

    /// Orders for interchangeable siblings: every permutation of the group.
    fn group_orders(&mut self, group: &[Expr]) -> Result<Vec<Order>, Error> {
        let mut member_orders = Vec::with_capacity(group.len());
        for &member in group {
            member_orders.push(self.orders(member)?);
        }
        let mut all = Vec::new();
        let mut permutation: Vec<usize> = (0..group.len()).collect();
        loop {
            let mut sequence = vec![Vec::new()];
            for &index in &permutation {
                sequence = product(sequence, member_orders[index].clone());
            }
            for order in sequence {
                if !all.contains(&order) && all.len() < CANDIDATE_LIMIT {
                    all.push(order);
                }
            }
            if all.len() >= CANDIDATE_LIMIT || !next_permutation(&mut permutation) {
                break;
            }
        }
        Ok(all)
    }
}

/// Every concatenation of one order from `left` and one from `right`,
/// keeping first occurrences only.
fn product(left: Vec<Order>, right: Vec<Order>) -> Vec<Order> {
    let mut result = Vec::new();
    for a in &left {
        for b in &right {
            let mut order = a.clone();
            for name in b {
                if !order.contains(name) {
                    order.push(*name);
                }
            }
            if !result.contains(&order) {
                result.push(order);
                if result.len() >= CANDIDATE_LIMIT {
                    return result;
                }
            }
        }
    }
    result
}

/// The next permutation in lexicographic order; `false` after the last.
fn next_permutation(items: &mut [usize]) -> bool {
    let Some(pivot) = (1..items.len()).rev().find(|&i| items[i - 1] < items[i]) else {
        return false;
    };
    let swap = (pivot..items.len())
        .rev()
        .find(|&i| items[i] > items[pivot - 1])
        .unwrap_or(pivot);
    items.swap(pivot - 1, swap);
    items[pivot..].reverse();
    true
}
