//! `lift_repeated`: naming the parts an expression computes more than
//! once (common subexpression elimination).
//!
//! What counts as repeated (see `docs/design/rewriting.md`):
//!
//! - a call or application reached more than once in the expression's
//!   graph: from two places, or twice within one (each distinct node is
//!   one definition, however many times it is written out);
//! - a group of two or more arguments shared by several sums, or by
//!   several scalar products: `a + b + c` and `a + b + d` share `a + b`
//!   (found by `groups`).
//!
//! Never lifted: numbers, symbols, containers (`tuple`, `matrix`), guarded
//! values (their value and conditions are searched), and what is not
//! entered (lambdas, rules, placeholders, binders, pending values). The
//! whole expression is never a definition of its own.
//!
//! A node whose construction over symbols would do more than reorder its
//! parts keeps its value inside (it is frozen and planned again): a fresh
//! symbol is a defined value, so `-s + s` would cancel where the input's
//! `-t + t`, with `t` possibly undefined, does not.
//!
//! Negated sums are not shared: `-(a - b)` and `b - a` are different nodes
//! in Verin's canonical form, so sharing them would break the contract
//! below.
//!
//! **The contract:** substituting the definitions back into the result's
//! expression, last definition first, gives the input node exactly. Each
//! definition's value uses only earlier symbols. Fresh symbols (printed
//! `_0`, `_1`, ...) are numbered in dependency order after the largest
//! fresh-symbol index in the input, so they never collide with an input
//! symbol, and identical calls give identical symbols.
//!
//! Cost: one visit per distinct node, plus the group search (proportional
//! to the shared-argument pairs it visits), plus one construction per
//! rebuilt node.

mod graph;
mod groups;
mod plan;

use verin_kernel::{Ctx, Error, Expr, Value};

use super::Heads;
use graph::Graph;

/// The result of [`lift_repeated`]: definitions `(symbol, value)` in
/// dependency order, and the expression rewritten over their symbols.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiftedExpression {
    pub definitions: Vec<(Expr, Expr)>,
    pub expression: Expr,
}

impl LiftedExpression {
    /// As the operation returns it: `[expression, symbol, value, symbol,
    /// value, ...]`.
    pub fn to_list(&self) -> Vec<Expr> {
        let mut list = Vec::with_capacity(1 + 2 * self.definitions.len());
        list.push(self.expression);
        for &(symbol, value) in &self.definitions {
            list.push(symbol);
            list.push(value);
        }
        list
    }

    /// Reads the operation's list form; `None` if it is not one.
    pub fn from_list(list: &[Expr]) -> Option<LiftedExpression> {
        let (&expression, rest) = list.split_first()?;
        let (pairs, []) = rest.as_chunks::<2>() else {
            return None;
        };
        Some(LiftedExpression {
            definitions: pairs
                .iter()
                .map(|&[symbol, value]| (symbol, value))
                .collect(),
            expression,
        })
    }

    pub(crate) fn to_value(&self) -> Value {
        Value::List(self.to_list().into_iter().map(Value::Expr).collect())
    }
}

/// Names the parts `e` computes more than once. Several expressions are
/// lifted together by passing them in a `tuple` (or a `matrix`).
pub fn lift_repeated(ctx: &Ctx<'_>, e: Expr) -> Result<LiftedExpression, Error> {
    let heads = Heads::of(ctx)?;
    let (mut graph, root) = Graph::of(ctx, heads, e)?;
    groups::regroup(ctx, &mut graph)?;
    let mut plan = plan::walk(&graph, root);
    if plan.is_none() {
        // Regrouping made a cycle: a bug, recovered from by lifting
        // without groups.
        (graph, _) = Graph::of(ctx, heads, e)?;
        plan = plan::walk(&graph, root);
    }
    loop {
        let (order, uses) = plan.ok_or_else(|| {
            Error::new(
                verin_kernel::ErrorKind::Internal,
                "an expression's graph has a cycle; please report this bug",
            )
        })?;
        match plan::rebuild(ctx, &graph, root, &order, &uses)? {
            plan::Rebuilt::Done(lifted) => return Ok(lifted),
            // Each round freezes at least one node with children, so this
            // ends.
            plan::Rebuilt::Frozen(nodes) => {
                for id in nodes {
                    let node = &mut graph.nodes[id as usize];
                    node.children.clear();
                    node.shape = graph::Shape::Leaf;
                    node.regrouped = false;
                }
                plan = plan::walk(&graph, root);
            }
        }
    }
}
