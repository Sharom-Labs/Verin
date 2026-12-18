//! The `substitute_back` checker of `lift_repeated`: substituting the
//! definitions back into the reduced expression must give the input node
//! modulo commutative argument order and associative grouping, without construction.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, FactBits, FunctionId, IdMap, NodeView, Value,
};

use super::Checks;
use super::polynomial::refuted_exactly;
use crate::certificate::LIFTED_DEFINITIONS;
use crate::core::lifted::{self, LiftTree, OrderTrees};

/// The checker's name, as the declarations spell it.
pub const SUBSTITUTE_BACK: &str = "substitute_back";

pub(crate) const CHECKS: Checks = Checks {
    verified: true,
    operations: &[("lift_repeated", SUBSTITUTE_BACK, Some(check_lift_repeated))],
    certificates: &[(
        LIFTED_DEFINITIONS,
        Some(|ctx, c| check_lifted_payload(ctx, &c.payload)),
    )],
};

/// `lift_repeated(expression) = [reduced, s1, v1, ...]`.
pub(crate) fn check_lift_repeated(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(input)], Value::List(items)) = (inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut parts = Vec::with_capacity(items.len() + 1);
    parts.push(*input);
    for item in items {
        let Value::Expr(e) = item else {
            return Ok(EvidenceLevel::Unsupported);
        };
        parts.push(*e);
    }
    check_lifted_payload(ctx, &parts)
}

/// A `lifted_definitions` payload: `[input, reduced, s1, v1, s2, v2, ...]`.
pub(crate) fn check_lifted_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let [input, reduced, definitions @ ..] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    if definitions.len() % 2 != 0 {
        return Ok(EvidenceLevel::Failed);
    }
    let mut indices = IdMap::default();
    for (index, &[symbol, _]) in definitions.as_chunks::<2>().0.iter().enumerate() {
        let NodeView::Symbol(id) = ctx.view(symbol)? else {
            return Ok(EvidenceLevel::Failed);
        };
        if ctx.symbol_definition(id)?.fresh.is_none() || indices.insert(symbol, index).is_some() {
            return Ok(EvidenceLevel::Failed);
        }
    }
    let mut lower = Lower {
        ctx,
        indices,
        leaves: IdMap::default(),
        tags: BTreeMap::new(),
        remaining: 32768,
        scope: 0,
        out_of_scope: false,
        scalar_definitions: true,
    };
    // A fresh symbol's ordinary scalar fact must not be used to permute
    // matrix factors after expanding a definition of that symbol.
    for &[_, value] in definitions.as_chunks::<2>().0 {
        lower.scalar_definitions &= ctx.facts(value)?.bits.contains(FactBits::SCALAR);
    }
    let Some(left) = lower.tree(*input, 128)? else {
        return Ok(EvidenceLevel::Inconclusive);
    };
    lower.scope = lower.indices.len();
    let Some(right) = lower.tree(*reduced, 128)? else {
        return Ok(EvidenceLevel::Inconclusive);
    };
    let mut values = Vec::new();
    for (i, &[_, value]) in definitions.as_chunks::<2>().0.iter().enumerate() {
        lower.scope = i;
        let Some(value) = lower.tree(value, 128)? else {
            return Ok(EvidenceLevel::Inconclusive);
        };
        values.push(value);
    }
    let answer = if lower.out_of_scope {
        Some(false)
    } else {
        lifted::check(&Lexical, &left, &right, &values)
    };
    match answer {
        Some(true) => Ok(EvidenceLevel::VerinProved),
        Some(false) => {
            let claim = ctx.construct_builtin(BuiltinFunction::Tuple, payload)?;
            Err(refuted_exactly(claim, "lifted definitions"))
        }
        None => Ok(EvidenceLevel::Inconclusive),
    }
}

struct Lexical;

impl OrderTrees for Lexical {
    fn before(&self, a: &LiftTree, b: &LiftTree) -> bool {
        compare(a, b).is_lt()
    }
}

// The core checks equality structurally; this order only arranges the
// commutative children the same way in independent normalizations.
fn compare(a: &LiftTree, b: &LiftTree) -> Ordering {
    fn key(t: &LiftTree) -> (u8, usize, usize) {
        match t {
            LiftTree::Leaf(i) => (0, *i, 0),
            LiftTree::Reference(i, leaf) => (1, *i, *leaf),
            LiftTree::Ordered(tag, _) => (2, *tag, 0),
            LiftTree::Commutative(tag, _) => (3, *tag, 0),
            LiftTree::Associative(tag, _) => (4, *tag, 0),
            LiftTree::Cons(_, _) => (5, 0, 0),
            LiftTree::Nil => (6, 0, 0),
        }
    }
    key(a).cmp(&key(b)).then_with(|| match (a, b) {
        (LiftTree::Ordered(_, a), LiftTree::Ordered(_, b))
        | (LiftTree::Commutative(_, a), LiftTree::Commutative(_, b))
        | (LiftTree::Associative(_, a), LiftTree::Associative(_, b)) => compare(a, b),
        (LiftTree::Cons(a, t), LiftTree::Cons(b, u)) => compare(a, b).then_with(|| compare(t, u)),
        _ => Ordering::Equal,
    })
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Tag {
    Call(FunctionId),
    Apply,
    Guarded,
    Conditions,
}

struct Lower<'a, 'w> {
    ctx: &'a Ctx<'w>,
    indices: IdMap<Expr, usize>,
    leaves: IdMap<Expr, usize>,
    tags: BTreeMap<Tag, usize>,
    remaining: usize,
    scope: usize,
    out_of_scope: bool,
    scalar_definitions: bool,
}

enum Order {
    Ordered,
    Commutative,
    Associative,
}

impl Lower<'_, '_> {
    fn node(&mut self, tag: Tag, children: LiftTree, order: Order) -> LiftTree {
        let i = self.tags.len();
        let id = *self.tags.entry(tag).or_insert(i);
        let children = Box::new(children);
        match order {
            Order::Ordered => LiftTree::Ordered(id, children),
            Order::Commutative => LiftTree::Commutative(id, children),
            Order::Associative => LiftTree::Associative(id, children),
        }
    }

    fn tree(&mut self, e: Expr, depth: usize) -> Result<Option<LiftTree>, Error> {
        if depth == 0 || self.remaining == 0 {
            return Ok(None);
        }
        self.remaining -= 1;
        self.ctx.check()?;
        Ok(Some(match self.ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                let Some(args) = self.children(arguments, depth - 1)? else {
                    return Ok(None);
                };
                let associative = function == BuiltinFunction::Add.id()
                    || (function == BuiltinFunction::Multiply.id()
                        && self.scalar_definitions
                        && self.ctx.facts(e)?.bits.contains(FactBits::SCALAR));
                let order = if associative {
                    Order::Associative
                } else {
                    Order::Ordered
                };
                self.node(Tag::Call(function), args, order)
            }
            NodeView::Apply { head, arguments } => {
                let Some(head) = self.tree(head, depth - 1)? else {
                    return Ok(None);
                };
                let Some(args) = self.children(arguments, depth - 1)? else {
                    return Ok(None);
                };
                self.node(Tag::Apply, cons(head, args), Order::Ordered)
            }
            NodeView::Guarded { value, conditions } => {
                let Some(value) = self.tree(value, depth - 1)? else {
                    return Ok(None);
                };
                let Some(conditions) = self.children(conditions, depth - 1)? else {
                    return Ok(None);
                };
                let conditions = self.node(Tag::Conditions, conditions, Order::Commutative);
                self.node(
                    Tag::Guarded,
                    cons(value, cons(conditions, LiftTree::Nil)),
                    Order::Ordered,
                )
            }
            _ => {
                let i = self.leaves.len();
                let leaf = *self.leaves.entry(e).or_insert(i);
                if let Some(&index) = self.indices.get(&e) {
                    self.out_of_scope |= index >= self.scope;
                    LiftTree::Reference(index, leaf)
                } else {
                    LiftTree::Leaf(leaf)
                }
            }
        }))
    }

    fn children(&mut self, args: &[Expr], depth: usize) -> Result<Option<LiftTree>, Error> {
        // The core and destructors both traverse the linked argument list.
        if args.len() >= 128 {
            return Ok(None);
        }
        let mut children = LiftTree::Nil;
        for &arg in args.iter().rev() {
            let Some(arg) = self.tree(arg, depth)? else {
                return Ok(None);
            };
            children = cons(arg, children);
        }
        Ok(Some(children))
    }
}

fn cons(head: LiftTree, tail: LiftTree) -> LiftTree {
    LiftTree::Cons(Box::new(head), Box::new(tail))
}
