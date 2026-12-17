//! The canonical structural order.
//!
//! Nodes order first by kind (integers, rationals, symbols, functions,
//! slots, lambdas, calls, applications, guarded values, pending values),
//! then within a kind by content. Children compare recursively. Symbols and
//! functions compare by identity (name, then decorations), never by
//! identifier, so the order depends only on structure.

use std::cmp::Ordering;

use cedar_arithmetic::Integer;

use crate::node::Node;
use crate::store::SymbolKey;
use crate::{Ctx, Expr, FunctionId, SymbolId};

fn rank(node: &Node) -> u8 {
    match node {
        Node::Integer(_) => 0,
        Node::Rational(_) => 1,
        Node::Symbol(_) => 2,
        Node::Function(_) => 3,
        Node::Slot(_) => 4,
        Node::Lambda { .. } => 5,
        Node::Call { .. } => 6,
        Node::Apply { .. } => 7,
        Node::Guarded { .. } => 8,
        Node::Pending(_) => 9,
    }
}

pub(super) fn compare(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let (left, right) = (&ctx.record_or_panic(a).node, &ctx.record_or_panic(b).node);
    rank(left)
        .cmp(&rank(right))
        .then_with(|| match (left, right) {
            (Node::Integer(x), Node::Integer(y)) => compare_integers(x, y),
            (Node::Rational(x), Node::Rational(y)) => {
                compare_integers(x.numerator(), y.numerator())
                    .then_with(|| compare_integers(x.denominator(), y.denominator()))
            }
            (Node::Symbol(x), Node::Symbol(y)) => compare_symbols(ctx, *x, *y),
            (Node::Function(f), Node::Function(g)) => compare_functions(ctx, *f, *g),
            (Node::Slot(i), Node::Slot(j)) => i.cmp(j),
            (Node::Lambda { arity: m, body: p }, Node::Lambda { arity: n, body: q }) => {
                m.cmp(n).then_with(|| compare(ctx, *p, *q))
            }
            (
                Node::Call {
                    function: f,
                    arguments: xs,
                },
                Node::Call {
                    function: g,
                    arguments: ys,
                },
            ) => compare_functions(ctx, *f, *g).then_with(|| compare_lists(ctx, xs, ys)),
            (
                Node::Apply {
                    head: f,
                    arguments: xs,
                },
                Node::Apply {
                    head: g,
                    arguments: ys,
                },
            ) => compare(ctx, *f, *g).then_with(|| compare_lists(ctx, xs, ys)),
            (
                Node::Guarded {
                    value: v,
                    conditions: xs,
                },
                Node::Guarded {
                    value: w,
                    conditions: ys,
                },
            ) => compare(ctx, *v, *w).then_with(|| compare_lists(ctx, xs, ys)),
            (Node::Pending(p), Node::Pending(q)) => {
                let key = |id| ctx.store().pending(id).map(|entry| entry.key);
                key(*p).cmp(&key(*q))
            }
            _ => unreachable!("nodes of equal rank have the same kind"),
        })
}

/// Lexicographic; a proper prefix comes first.
fn compare_lists(ctx: &Ctx<'_>, xs: &[Expr], ys: &[Expr]) -> Ordering {
    for (x, y) in xs.iter().zip(ys) {
        let order = compare(ctx, *x, *y);
        if order != Ordering::Equal {
            return order;
        }
    }
    xs.len().cmp(&ys.len())
}

/// Numeric order, from the representation alone: `Big` values never fit in
/// an `i64`, so they lie beyond every `Small` on their side of zero.
pub(crate) fn compare_integers(a: &Integer, b: &Integer) -> Ordering {
    match (a, b) {
        (Integer::Small(x), Integer::Small(y)) => x.cmp(y),
        (Integer::Small(_), Integer::Big { negative, .. }) => {
            if *negative {
                Ordering::Greater
            } else {
                Ordering::Less
            }
        }
        (Integer::Big { negative, .. }, Integer::Small(_)) => {
            if *negative {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        }
        (
            Integer::Big {
                negative: m,
                limbs: xs,
            },
            Integer::Big {
                negative: n,
                limbs: ys,
            },
        ) => match (m, n) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => compare_magnitudes(xs, ys),
            (true, true) => compare_magnitudes(ys, xs),
        },
    }
}

/// Little-endian limbs without leading zeros: more limbs is larger, then
/// limbs compare from the top.
fn compare_magnitudes(xs: &[u64], ys: &[u64]) -> Ordering {
    xs.len()
        .cmp(&ys.len())
        .then_with(|| xs.iter().rev().cmp(ys.iter().rev()))
}

fn compare_symbols(ctx: &Ctx<'_>, x: SymbolId, y: SymbolId) -> Ordering {
    let store = ctx.store();
    let (Some(a), Some(b)) = (store.symbol(x), store.symbol(y)) else {
        unreachable!("symbol nodes always have a definition");
    };
    match (&a.key, &b.key) {
        (
            SymbolKey::Named {
                name: m,
                decorations: p,
            },
            SymbolKey::Named {
                name: n,
                decorations: q,
            },
        ) => m.cmp(n).then_with(|| p.cmp(q)),
        (SymbolKey::Named { .. }, SymbolKey::Fresh { .. }) => Ordering::Less,
        (SymbolKey::Fresh { .. }, SymbolKey::Named { .. }) => Ordering::Greater,
        (
            SymbolKey::Fresh {
                invocation: i,
                local_index: m,
                decorations: p,
            },
            SymbolKey::Fresh {
                invocation: j,
                local_index: n,
                decorations: q,
            },
        ) => i.cmp(j).then_with(|| m.cmp(n)).then_with(|| p.cmp(q)),
    }
}

fn compare_functions(ctx: &Ctx<'_>, f: FunctionId, g: FunctionId) -> Ordering {
    if f == g {
        return Ordering::Equal;
    }
    let registry = ctx.registry();
    let (Some(a), Some(b)) = (
        registry.function_descriptor(f),
        registry.function_descriptor(g),
    ) else {
        unreachable!("only registered functions are stored");
    };
    a.name
        .cmp(&b.name)
        .then_with(|| a.decorations.cmp(&b.decorations))
}
