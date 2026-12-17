use cedar_arithmetic::{Integer, Rational};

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
    Lambda { arity: u32, body: Expr },
    /// A named function applied to arguments, such as `sin(x)`.
    Call { function: FunctionId, arguments: &'w [Expr] },
    /// A non-named head applied to arguments, such as `f′(x)`.
    Apply { head: Expr, arguments: &'w [Expr] },
    /// A value with the conditions under which it is defined, such as
    /// `1  (x ≠ 0)`. Conditions are a set: sorted canonically, deduplicated.
    Guarded { value: Expr, conditions: &'w [Expr] },
    /// A deferred value that has not been forced yet.
    Pending(PendingId),
}
