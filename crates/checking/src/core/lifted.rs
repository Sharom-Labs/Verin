//! Structural substitution, modulo commutative argument order and grouping.
//! Tags and leaves are local, injective indices supplied by the adapter.

// Charon does not link `Option`'s `Try` implementation here.
#![expect(clippy::question_mark)]

pub(crate) enum LiftTree {
    Leaf(usize),
    // The value of definition i sees only definitions strictly before i.
    Reference(usize, usize),
    Ordered(usize, Box<LiftTree>),
    Commutative(usize, Box<LiftTree>),
    Associative(usize, Box<LiftTree>),
    Cons(Box<LiftTree>, Box<LiftTree>),
    Nil,
}

/// Ordering affects only how often equivalent expressions are recognized.
/// The proof of soundness of insertion does not assume an order law.
pub(crate) trait OrderTrees {
    fn before(&self, a: &LiftTree, b: &LiftTree) -> bool;
}

fn insert<A: OrderTrees>(order: &A, a: LiftTree, xs: LiftTree) -> LiftTree {
    if let LiftTree::Cons(x, tail) = xs {
        if order.before(&x, &a) {
            LiftTree::Cons(x, Box::new(insert(order, a, *tail)))
        } else {
            LiftTree::Cons(Box::new(a), Box::new(LiftTree::Cons(x, tail)))
        }
    } else {
        LiftTree::Cons(Box::new(a), Box::new(xs))
    }
}

fn sort<A: OrderTrees>(order: &A, xs: LiftTree) -> LiftTree {
    if let LiftTree::Cons(x, tail) = xs {
        insert(order, *x, sort(order, *tail))
    } else {
        xs
    }
}

// Keep flattened argument lists bounded too: a deep sequence of grouped
// sums can otherwise place every leaf in a single recursive list.
fn push(a: LiftTree, tail: LiftTree, room: usize) -> Option<(LiftTree, usize)> {
    if room == 0 {
        None
    } else {
        Some((LiftTree::Cons(Box::new(a), Box::new(tail)), room - 1))
    }
}

fn prepend(xs: LiftTree, tail: LiftTree, room: usize) -> Option<(LiftTree, usize)> {
    match xs {
        LiftTree::Nil => Some((tail, room)),
        LiftTree::Cons(a, rest) => {
            let Some((tail, r)) = prepend(*rest, tail, room) else {
                return None;
            };
            push(*a, tail, r)
        }
        _ => push(xs, tail, room),
    }
}

fn regroup(tag: usize, xs: LiftTree, room: usize) -> Option<(LiftTree, usize)> {
    if let LiftTree::Cons(x, rest) = xs {
        let Some((tail, r)) = regroup(tag, *rest, room) else {
            return None;
        };
        match *x {
            LiftTree::Associative(t, children) if t == tag => prepend(*children, tail, r),
            _ => push(*x, tail, r),
        }
    } else {
        Some((xs, room))
    }
}

// The node allowance is threaded through both children and through each
// reference expansion, so a small DAG cannot exhaust memory by unfolding.
fn normalize<A: OrderTrees>(
    order: &A,
    tree: &LiftTree,
    definitions: &[LiftTree],
    scope: usize,
    fuel: usize,
    depth: usize,
) -> Option<(LiftTree, usize)> {
    if fuel == 0 || depth == 0 {
        return None;
    }
    let remaining = fuel - 1;
    let depth = depth - 1;
    match tree {
        LiftTree::Leaf(i) => Some((LiftTree::Leaf(*i), remaining)),
        LiftTree::Reference(i, leaf) => {
            if *i < scope && *i < definitions.len() {
                normalize(order, &definitions[*i], definitions, *i, remaining, depth)
            } else {
                Some((LiftTree::Leaf(*leaf), remaining))
            }
        }
        LiftTree::Ordered(tag, children) => {
            let Some((tail, r)) = normalize(order, children, definitions, scope, remaining, depth)
            else {
                return None;
            };
            Some((LiftTree::Ordered(*tag, Box::new(tail)), r))
        }
        LiftTree::Commutative(tag, children) => {
            let Some((tail, r)) = normalize(order, children, definitions, scope, remaining, depth)
            else {
                return None;
            };
            Some((LiftTree::Commutative(*tag, Box::new(sort(order, tail))), r))
        }
        LiftTree::Associative(tag, children) => {
            let Some((tail, r)) = normalize(order, children, definitions, scope, remaining, depth)
            else {
                return None;
            };
            let Some((flat, _)) = regroup(*tag, tail, 128) else {
                return None;
            };
            Some((LiftTree::Associative(*tag, Box::new(sort(order, flat))), r))
        }
        LiftTree::Cons(a, b) => {
            let Some((a, r)) = normalize(order, a, definitions, scope, remaining, depth) else {
                return None;
            };
            let Some((b, r)) = normalize(order, b, definitions, scope, r, depth) else {
                return None;
            };
            Some((LiftTree::Cons(Box::new(a), Box::new(b)), r))
        }
        LiftTree::Nil => Some((LiftTree::Nil, remaining)),
    }
}

fn same(a: &LiftTree, b: &LiftTree) -> bool {
    match (a, b) {
        (LiftTree::Leaf(a), LiftTree::Leaf(b)) => *a == *b,
        (LiftTree::Ordered(a, as_), LiftTree::Ordered(b, bs_))
        | (LiftTree::Commutative(a, as_), LiftTree::Commutative(b, bs_))
        | (LiftTree::Associative(a, as_), LiftTree::Associative(b, bs_)) => {
            *a == *b && same(as_, bs_)
        }
        (LiftTree::Cons(a, as_), LiftTree::Cons(b, bs_)) => same(a, b) && same(as_, bs_),
        (LiftTree::Nil, LiftTree::Nil) => true,
        _ => false,
    }
}

pub(crate) fn check<A: OrderTrees>(
    order: &A,
    input: &LiftTree,
    reduced: &LiftTree,
    definitions: &[LiftTree],
) -> Option<bool> {
    let Some((input, _)) = normalize(order, input, definitions, 0, 32768, 256) else {
        return None;
    };
    let Some((candidate, _)) =
        normalize(order, reduced, definitions, definitions.len(), 32768, 256)
    else {
        return None;
    };
    Some(same(&input, &candidate))
}
