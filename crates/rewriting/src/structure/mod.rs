//! Structural operations on large expressions: free symbols, operation
//! counts, substitution, and lifting repeated subexpressions.
//!
//! Every operation here works on the expression as a DAG of interned nodes:
//! each distinct node is visited once, whatever the number of places it
//! occurs, so the cost is linear in the number of distinct nodes even when
//! the written-out tree is exponentially larger.
//!
//! What every operation enters (see [`Part`]):
//!
//! - calls and applications, through their arguments (and head);
//! - guarded values, through the value and its conditions;
//! - containers (`tuple`, `matrix`) like calls, but a container is never an
//!   operation of its own: it is not counted and never lifted.
//!
//! Lambdas, rules, placeholders, and pending values are entered only where
//! an operation says so: their insides are bound (slots, placeholders) or
//! not computed yet. The binders `for_all` and `exists` bind the symbols
//! listed before their body.

mod complete;
mod description;
mod free_symbols;
mod operation_count;
mod repeated;
mod substitution;

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FunctionId, NodeView};

use crate::functions::Functions;

pub(crate) use complete::incomplete_parts;
pub use complete::{COMPLETE_OUTCOME, UNEVALUATED_OPERATION, is_complete};
pub(crate) use description::describe;
pub use free_symbols::free_symbols;
pub use operation_count::operation_count;
pub use repeated::{LiftedExpression, lift_repeated};
pub use substitution::{substitute, substitute_exact};

/// The functions the structural operations treat specially.
#[derive(Clone, Copy)]
pub(crate) struct Heads {
    rewriting: Functions,
    matrix: Option<FunctionId>,
}

impl Heads {
    pub(crate) fn of(ctx: &Ctx<'_>) -> Result<Heads, Error> {
        Ok(Heads {
            rewriting: Functions::of(ctx)?,
            matrix: ctx.registry().function("matrix"),
        })
    }

    /// `tuple` and `matrix`: structure, not computation.
    pub(crate) fn is_container(self, function: FunctionId) -> bool {
        function == BuiltinFunction::Tuple.id() || Some(function) == self.matrix
    }

    /// `for_all` and `exists`: their arguments but the last are the
    /// symbols they bind.
    pub(crate) fn is_binder(self, function: FunctionId) -> bool {
        function == BuiltinFunction::ForAll.id() || function == BuiltinFunction::Exists.id()
    }

    /// Rules and placeholders: bound pattern pieces.
    pub(crate) fn is_pattern(self, function: FunctionId) -> bool {
        function == self.rewriting.rule || function == self.rewriting.pattern_variable
    }
}

/// How the structural operations see one node.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Part<'w> {
    /// Numbers, symbols, function values, slots, and calls without
    /// arguments (`true`): nothing inside.
    Leaf,
    /// Lambdas, rules, placeholders, binders, and pending values.
    Opaque,
    /// `tuple(...)` and `matrix(...)`.
    Container {
        function: FunctionId,
        arguments: &'w [Expr],
    },
    Call {
        function: FunctionId,
        arguments: &'w [Expr],
    },
    Apply {
        head: Expr,
        arguments: &'w [Expr],
    },
    Guarded {
        value: Expr,
        conditions: &'w [Expr],
    },
}

pub(crate) fn part<'w>(ctx: &Ctx<'w>, heads: Heads, e: Expr) -> Result<Part<'w>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => {
            if arguments.is_empty() {
                Part::Leaf
            } else if heads.is_container(function) {
                Part::Container {
                    function,
                    arguments,
                }
            } else if heads.is_binder(function) || heads.is_pattern(function) {
                Part::Opaque
            } else {
                Part::Call {
                    function,
                    arguments,
                }
            }
        }
        NodeView::Apply { head, arguments } => Part::Apply { head, arguments },
        NodeView::Guarded { value, conditions } => Part::Guarded { value, conditions },
        NodeView::Lambda { .. } | NodeView::Operator { .. } | NodeView::Pending(_) => Part::Opaque,
        NodeView::Integer(_)
        | NodeView::Rational(_)
        | NodeView::Symbol(_)
        | NodeView::Function(_)
        | NodeView::Slot(_) => Part::Leaf,
    })
}
