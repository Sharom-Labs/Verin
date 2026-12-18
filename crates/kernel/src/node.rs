use cedar_arithmetic::{Integer, Rational};

use crate::store::SymbolKey;
use crate::{Expr, FunctionId, PendingId, SymbolId};

/// A read-only view of one node.
///
/// The kernel knows the shape of nodes, never their meaning: what `Call` of
/// a given function means is defined by the crate that registered it.
#[derive(Clone, Copy, Debug)]
pub enum NodeView<'w> {
    Integer(&'w Integer),
    Rational(&'w Rational),
    Symbol(SymbolId),
    /// A function as a value, such as `sin` itself.
    Function(FunctionId),
    /// Argument `n` of the enclosing formula (see `Lambda`).
    Slot(u32),
    /// An anonymous function: identity by formula. The body uses `Slot`s.
    Lambda {
        arity: u32,
        body: Expr,
    },
    /// A named function applied to arguments, such as `sin(x)`.
    Call {
        function: FunctionId,
        arguments: &'w [Expr],
    },
    /// A non-named head applied to arguments, such as `f′(x)`.
    Apply {
        head: Expr,
        arguments: &'w [Expr],
    },
    /// A value with the conditions under which it is defined, such as
    /// `1  (x ≠ 0)`. Conditions are a set: sorted canonically, deduplicated.
    Guarded {
        value: Expr,
        conditions: &'w [Expr],
    },
    /// A deferred value that has not been forced yet.
    Pending(PendingId),
    /// A map from functions to functions.
    Operator {
        name: Option<&'w str>,
        formula: Expr,
    },
}

/// What kind of node a handle refers to, without its contents: the variant
/// [`NodeView`] would report, and for a call its function. Cheaper than a
/// view where only the kind matters (a binding choosing a class for a
/// value), and returned with the handle by
/// [`Ctx::construct_with_kind`](crate::Ctx::construct_with_kind).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NodeKind {
    Integer,
    Rational,
    Symbol,
    Function,
    Slot,
    Lambda,
    Call(FunctionId),
    Apply,
    Guarded,
    Pending,
    Operator,
}

/// A stored node. Children are handles in the same workspace, which are
/// canonical, so derived equality is structural equality.
///
/// An explicit tag byte (no niche in a field's spare values), so reading
/// the variant is one load: matching on nodes is the inner loop of
/// comparison and construction.
#[derive(Clone, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum Node {
    Integer(Integer),
    /// Boxed: a rational is two integers, and inline it would make every
    /// node (and so every record) twice as large.
    Rational(Box<Rational>),
    /// `order` is a function of the symbol's identity (see
    /// [`SymbolOrder`]), so it never makes equal symbols differ.
    Symbol {
        id: SymbolId,
        order: SymbolOrder,
    },
    Function(FunctionId),
    Slot(u32),
    Lambda {
        arity: u32,
        body: Expr,
    },
    Call {
        function: FunctionId,
        arguments: Box<[Expr]>,
    },
    Apply {
        head: Expr,
        arguments: Box<[Expr]>,
    },
    Guarded {
        value: Expr,
        conditions: Box<[Expr]>,
    },
    Pending(PendingId),
    Operator {
        name: Option<Box<str>>,
        formula: Expr,
    },
}

impl Node {
    #[inline]
    pub(crate) fn kind(&self) -> NodeKind {
        match self {
            Node::Integer(_) => NodeKind::Integer,
            Node::Rational(_) => NodeKind::Rational,
            Node::Symbol { .. } => NodeKind::Symbol,
            Node::Function(_) => NodeKind::Function,
            Node::Slot(_) => NodeKind::Slot,
            Node::Lambda { .. } => NodeKind::Lambda,
            Node::Call { function, .. } => NodeKind::Call(*function),
            Node::Apply { .. } => NodeKind::Apply,
            Node::Guarded { .. } => NodeKind::Guarded,
            Node::Pending(_) => NodeKind::Pending,
            Node::Operator { .. } => NodeKind::Operator,
        }
    }

    pub(crate) fn view(&self) -> NodeView<'_> {
        match self {
            Node::Integer(value) => NodeView::Integer(value),
            Node::Rational(value) => NodeView::Rational(value),
            Node::Symbol { id, .. } => NodeView::Symbol(*id),
            Node::Function(id) => NodeView::Function(*id),
            Node::Slot(index) => NodeView::Slot(*index),
            Node::Lambda { arity, body } => NodeView::Lambda {
                arity: *arity,
                body: *body,
            },
            Node::Call {
                function,
                arguments,
            } => NodeView::Call {
                function: *function,
                arguments,
            },
            Node::Apply { head, arguments } => NodeView::Apply {
                head: *head,
                arguments,
            },
            Node::Guarded { value, conditions } => NodeView::Guarded {
                value: *value,
                conditions,
            },
            Node::Pending(id) => NodeView::Pending(*id),
            Node::Operator { name, formula } => NodeView::Operator {
                name: name.as_deref(),
                formula: *formula,
            },
        }
    }

    /// The child handles, in order.
    pub(crate) fn children(&self) -> impl Iterator<Item = Expr> + '_ {
        let (first, rest): (Option<Expr>, &[Expr]) = match self {
            Node::Lambda { body, .. } | Node::Operator { formula: body, .. } => (Some(*body), &[]),
            Node::Call { arguments, .. } => (None, arguments),
            Node::Apply { head, arguments } => (Some(*head), arguments),
            Node::Guarded { value, conditions } => (Some(*value), conditions),
            _ => (None, &[]),
        };
        first.into_iter().chain(rest.iter().copied())
    }

    /// Heap bytes owned by the node, for engine-memory accounting.
    pub(crate) fn heap_bytes(&self) -> u64 {
        let expr = std::mem::size_of::<Expr>() as u64;
        match self {
            Node::Integer(value) => integer_heap_bytes(value),
            Node::Rational(value) => {
                std::mem::size_of::<Rational>() as u64
                    + integer_heap_bytes(value.numerator())
                    + integer_heap_bytes(value.denominator())
            }
            Node::Call { arguments, .. } | Node::Apply { arguments, .. } => {
                arguments.len() as u64 * expr
            }
            Node::Guarded { conditions, .. } => conditions.len() as u64 * expr,
            Node::Operator { name, .. } => name.as_ref().map_or(0, |name| name.len() as u64),
            _ => 0,
        }
    }
}

/// A prefix of a symbol's canonical sort key, kept in its node so that
/// comparing two symbols rarely needs their definitions.
///
/// Symbols order by kind (named before fresh), then by name (bytewise) or
/// invocation, then by the rest of their identity. `prefix` holds the first
/// eight bytes of the name, zero-padded and big-endian (zero is the least
/// byte, and a proper prefix of a name orders first), or the high half of
/// the invocation. So when two orders differ they order the symbols as
/// their full keys do; when equal, the full keys decide.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct SymbolOrder {
    fresh: bool,
    prefix: u64,
}

impl SymbolOrder {
    pub(crate) fn of(key: &SymbolKey) -> SymbolOrder {
        match key {
            SymbolKey::Named { name, .. } => {
                let mut bytes = [0u8; 8];
                let head = &name.as_bytes()[..name.len().min(8)];
                bytes[..head.len()].copy_from_slice(head);
                SymbolOrder {
                    fresh: false,
                    prefix: u64::from_be_bytes(bytes),
                }
            }
            SymbolKey::Fresh { invocation, .. } => SymbolOrder {
                fresh: true,
                prefix: (invocation >> 64) as u64,
            },
        }
    }
}

/// Values beyond the `i64` range keep their limbs on the heap.
fn integer_heap_bytes(value: &Integer) -> u64 {
    match value.to_i64() {
        Some(_) => 0,
        None => value.magnitude_limbs().len() as u64 * 8,
    }
}
