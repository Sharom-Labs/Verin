//! The canonical structural order.
//!
//! Nodes order first by kind (integers, rationals, symbols, functions,
//! slots, lambdas, calls, applications, guarded values, pending values),
//! then within a kind by content. Children compare recursively. Symbols and
//! functions compare by identity (name, then decorations), never by
//! identifier, so the order depends only on structure.

use std::cmp::Ordering;

use crate::node::Node;
use crate::store::{PendingEntry, SymbolKey};
use crate::{Certificate, Ctx, Expr, FunctionId, NodeKind, PendingId, SymbolId, Truth, Value};

fn rank(node: &Node) -> u8 {
    match node {
        Node::Integer(_) => 0,
        Node::Rational(_) => 1,
        Node::Symbol { .. } => 2,
        Node::Function(_) => 3,
        Node::Slot(_) => 4,
        Node::Lambda { .. } => 5,
        Node::Call { .. } => 6,
        Node::Apply { .. } => 7,
        Node::Guarded { .. } => 8,
        Node::Pending(_) => 9,
        Node::Operator { .. } => 10,
    }
}

fn kind_rank(kind: NodeKind) -> u8 {
    match kind {
        NodeKind::Integer => 0,
        NodeKind::Rational => 1,
        NodeKind::Symbol => 2,
        NodeKind::Function => 3,
        NodeKind::Slot => 4,
        NodeKind::Lambda => 5,
        NodeKind::Call(_) => 6,
        NodeKind::Apply => 7,
        NodeKind::Guarded => 8,
        NodeKind::Pending => 9,
        NodeKind::Operator => 10,
    }
}

/// How `e` orders against every node of `kind`: by kind, and for calls by
/// function (`Equal` when `e` is of that kind).
pub(super) fn compare_kind(ctx: &Ctx<'_>, e: Expr, kind: NodeKind) -> Ordering {
    let node = &ctx.record_or_panic(e).node;
    rank(node)
        .cmp(&kind_rank(kind))
        .then_with(|| match (node, kind) {
            (Node::Call { function, .. }, NodeKind::Call(other)) => {
                compare_functions(ctx, *function, other)
            }
            _ => Ordering::Equal,
        })
}

pub(super) fn compare(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let (left, right) = (&ctx.record_or_panic(a).node, &ctx.record_or_panic(b).node);
    rank(left)
        .cmp(&rank(right))
        .then_with(|| match (left, right) {
            (Node::Integer(x), Node::Integer(y)) => x.cmp(y),
            // Numeric order: lowest terms make equal values equal nodes.
            (Node::Rational(x), Node::Rational(y)) => x.cmp(y),
            (Node::Symbol { id: x, order: p }, Node::Symbol { id: y, order: q }) => {
                p.cmp(q).then_with(|| compare_symbols(ctx, *x, *y))
            }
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
            (
                Node::Operator {
                    name: n,
                    formula: f,
                },
                Node::Operator {
                    name: m,
                    formula: g,
                },
            ) => n.cmp(m).then_with(|| compare(ctx, *f, *g)),
            (Node::Pending(p), Node::Pending(q)) => compare_pending(ctx, *p, *q),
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

/// Deferred calls order by what they compute, never by a hash of it: the
/// operation's name, its arguments, and the settings they captured.
#[cold]
fn compare_pending(ctx: &Ctx<'_>, p: PendingId, q: PendingId) -> Ordering {
    let store = ctx.store();
    let (Some(a), Some(b)) = (store.pending(p), store.pending(q)) else {
        unreachable!("pending nodes always have an entry");
    };
    let registry = ctx.registry();
    let settings = |entry: &PendingEntry| {
        let (precision, rounding) = entry.spec.settings.result_key();
        (precision, rounding as u8)
    };
    let stop = |entry: &PendingEntry| entry.unbounded.as_ref().map(|pending| pending.stop);
    registry
        .operation_name(a.spec.operation)
        .cmp(registry.operation_name(b.spec.operation))
        .then_with(|| compare_values(ctx, &a.spec.arguments, &b.spec.arguments))
        .then_with(|| settings(a).cmp(&settings(b)))
        .then_with(|| stop(a).cmp(&stop(b)))
}

fn value_rank(value: &Value) -> u8 {
    match value {
        Value::Nothing => 0,
        Value::Bool(_) => 1,
        Value::Truth(_) => 2,
        Value::Integer(_) => 3,
        Value::Text(_) => 4,
        Value::Expr(_) => 5,
        Value::List(_) => 6,
        Value::Certificate(_) => 7,
        Value::CostFunction(_) => 8,
    }
}

/// Lexicographic; a proper prefix comes first.
fn compare_values(ctx: &Ctx<'_>, xs: &[Value], ys: &[Value]) -> Ordering {
    let kind = |certificate: &Certificate| {
        let descriptor = ctx.registry().certificate_kind_descriptor(certificate.kind);
        descriptor.map(|kind| kind.name.as_str())
    };
    for (x, y) in xs.iter().zip(ys) {
        let order = value_rank(x)
            .cmp(&value_rank(y))
            .then_with(|| match (x, y) {
                (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
                (Value::Truth(x), Value::Truth(y)) => compare_truths(ctx, x, y),
                (Value::Integer(x), Value::Integer(y)) => x.cmp(y),
                (Value::Text(x), Value::Text(y)) => x.cmp(y),
                (Value::Expr(x), Value::Expr(y)) => compare(ctx, *x, *y),
                (Value::List(xs), Value::List(ys)) => compare_values(ctx, xs, ys),
                // By name: numbers follow the order of registration.
                (Value::Certificate(x), Value::Certificate(y)) => kind(x)
                    .cmp(&kind(y))
                    .then_with(|| compare(ctx, x.claim, y.claim))
                    .then_with(|| compare_lists(ctx, &x.payload, &y.payload))
                    .then_with(|| x.cites.cmp(&y.cites)),
                // Nothing is equal to itself, and a callback is never
                // deferred.
                _ => Ordering::Equal,
            });
        if order != Ordering::Equal {
            return order;
        }
    }
    xs.len().cmp(&ys.len())
}

fn compare_truths(ctx: &Ctx<'_>, x: &Truth, y: &Truth) -> Ordering {
    let rank = |truth: &Truth| match truth {
        Truth::True => 0,
        Truth::False => 1,
        Truth::Unknown => 2,
        Truth::UnknownWith(_) => 3,
    };
    match (x, y) {
        (Truth::UnknownWith(p), Truth::UnknownWith(q)) => compare(ctx, *p, *q),
        _ => rank(x).cmp(&rank(y)),
    }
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
