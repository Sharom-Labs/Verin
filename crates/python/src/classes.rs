//! The Python class tree (docs/design/expressions-and-types.md): every
//! value is an `Expression`, wrapped in the most specific class for its
//! node. Classes so far:
//!
//! ```text
//! Expression
//! ├── Number
//! │   ├── Integer
//! │   └── Rational
//! ├── Symbol
//! ├── Function
//! ├── FunctionCall
//! ├── Condition
//! └── SetExpression
//! ```
//!
//! Sums, products, and powers stay plain `Expression`s. A guarded value
//! takes the class of the value it guards, so `x/x` (`1  (x ≠ 0)`) is an
//! `Integer` and a guarded condition is still a `Condition`.

use std::sync::{Arc, OnceLock};

use cedar::{BuiltinFunction, Ctx, Error, Expr, FunctionId, NodeView, Workspace};
use pyo3::PyClassInitializer;
use pyo3::prelude::*;

use crate::expression::Expression;

/// Which class wraps a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Expression,
    Integer,
    Rational,
    Symbol,
    Function,
    FunctionCall,
    Condition,
    SetExpression,
}

/// Every number.
#[pyclass(module = "cedar", name = "Number", extends = Expression, subclass, frozen)]
pub(crate) struct Number {}

/// An exact integer.
#[pyclass(module = "cedar", name = "Integer", extends = Number, frozen)]
pub(crate) struct Integer {}

/// An exact rational that is not an integer, in lowest terms.
#[pyclass(module = "cedar", name = "Rational", extends = Number, frozen)]
pub(crate) struct Rational {}

/// A value in its domain (by default `Complexes`).
#[pyclass(module = "cedar", name = "Symbol", extends = Expression, frozen)]
pub(crate) struct Symbol {}

/// A function as a value, such as `sin` itself.
#[pyclass(module = "cedar", name = "Function", extends = Expression, frozen)]
pub(crate) struct Function {}

/// A function applied to arguments, such as `sin(x)`.
#[pyclass(module = "cedar", name = "FunctionCall", extends = Expression, frozen)]
pub(crate) struct FunctionCall {}

/// Relations, logic, quantifiers, and `Condition.true` and `Condition.false`.
#[pyclass(module = "cedar", name = "Condition", extends = Expression, frozen)]
pub(crate) struct Condition {}

/// Any set: `Reals`, `Interval(0, 1)`, ...
#[pyclass(module = "cedar", name = "SetExpression", extends = Expression, frozen)]
pub(crate) struct SetExpression {}

/// Python's hash for a content hash.
pub(crate) fn fold(hash: u128) -> u64 {
    (hash as u64) ^ ((hash >> 64) as u64)
}

/// A result handle with what its Python object needs, read inside the
/// engine call: its class and its hash.
pub(crate) struct Described {
    handle: Expr,
    kind: Kind,
    hash: u64,
}

impl Described {
    pub(crate) fn of(ctx: &Ctx<'_>, handle: Expr) -> Result<Described, Error> {
        Ok(Described {
            handle,
            kind: kind_of(ctx, handle)?,
            hash: fold(ctx.content_hash(handle)),
        })
    }

    pub(crate) fn wrap(self, py: Python<'_>, workspace: Arc<Workspace>) -> PyResult<Py<PyAny>> {
        build(py, workspace, self.handle, self.kind, self.hash)
    }
}

/// The Python object for a handle in `workspace`, in the class for `kind`,
/// outside an engine call (as for the expressions an error carries).
pub(crate) fn wrap(
    py: Python<'_>,
    workspace: Arc<Workspace>,
    handle: Expr,
    kind: Kind,
) -> PyResult<Py<PyAny>> {
    // A handle that is not valid there hashes by its bits, consistent
    // with `==`.
    let hash = match workspace.content_hash(handle) {
        Ok(hash) => fold(hash),
        Err(_) => handle.to_bits(),
    };
    build(py, workspace, handle, kind, hash)
}

fn build(
    py: Python<'_>,
    workspace: Arc<Workspace>,
    handle: Expr,
    kind: Kind,
    hash: u64,
) -> PyResult<Py<PyAny>> {
    let base = PyClassInitializer::from(Expression {
        handle,
        workspace,
        hash,
    });
    match kind {
        Kind::Expression => any(Py::new(py, base)),
        Kind::Integer => any(Py::new(
            py,
            base.add_subclass(Number {}).add_subclass(Integer {}),
        )),
        Kind::Rational => any(Py::new(
            py,
            base.add_subclass(Number {}).add_subclass(Rational {}),
        )),
        Kind::Symbol => any(Py::new(py, base.add_subclass(Symbol {}))),
        Kind::Function => any(Py::new(py, base.add_subclass(Function {}))),
        Kind::FunctionCall => any(Py::new(py, base.add_subclass(FunctionCall {}))),
        Kind::Condition => any(Py::new(py, base.add_subclass(Condition {}))),
        Kind::SetExpression => any(Py::new(py, base.add_subclass(SetExpression {}))),
    }
}

fn any<T>(object: PyResult<Py<T>>) -> PyResult<Py<PyAny>> {
    object.map(Py::into_any)
}

/// The class a value belongs in. Cheap: one node read for most values.
pub(crate) fn kind_of(ctx: &Ctx<'_>, mut e: Expr) -> Result<Kind, Error> {
    loop {
        return Ok(match ctx.view(e)? {
            NodeView::Integer(_) => Kind::Integer,
            NodeView::Rational(_) => Kind::Rational,
            NodeView::Symbol(_) => Kind::Symbol,
            NodeView::Function(_) | NodeView::Lambda { .. } => Kind::Function,
            NodeView::Apply { .. } => Kind::FunctionCall,
            NodeView::Guarded { value, .. } => {
                e = value;
                continue;
            }
            NodeView::Call { function, .. } => call_kind(function),
            NodeView::Slot(_) | NodeView::Pending(_) => Kind::Expression,
        });
    }
}

const ARITHMETIC: [BuiltinFunction; 3] = [
    BuiltinFunction::Add,
    BuiltinFunction::Multiply,
    BuiltinFunction::Power,
];

const CONDITIONS: [BuiltinFunction; 15] = [
    BuiltinFunction::Equal,
    BuiltinFunction::NotEqual,
    BuiltinFunction::Less,
    BuiltinFunction::LessOrEqual,
    BuiltinFunction::Greater,
    BuiltinFunction::GreaterOrEqual,
    BuiltinFunction::Element,
    BuiltinFunction::And,
    BuiltinFunction::Or,
    BuiltinFunction::Not,
    BuiltinFunction::Implies,
    BuiltinFunction::ForAll,
    BuiltinFunction::Exists,
    BuiltinFunction::True,
    BuiltinFunction::False,
];

/// The functions whose calls are sets, by registered name.
const SETS: &[&str] = &[
    "Naturals",
    "Integers",
    "Rationals",
    "Reals",
    "Complexes",
    "ExtendedReals",
    "ExtendedComplexes",
    "PositiveReals",
    "NonnegativeReals",
    "NegativeReals",
    "NonpositiveReals",
    "Interval",
];

fn set_functions() -> &'static [FunctionId] {
    static IDS: OnceLock<Vec<FunctionId>> = OnceLock::new();
    IDS.get_or_init(|| {
        let registry = cedar::registry();
        SETS.iter()
            .filter_map(|name| registry.function(name))
            .collect()
    })
}

fn call_kind(function: FunctionId) -> Kind {
    if ARITHMETIC.iter().any(|f| f.id() == function) {
        Kind::Expression
    } else if CONDITIONS.iter().any(|f| f.id() == function) {
        Kind::Condition
    } else if set_functions().contains(&function) {
        Kind::SetExpression
    } else {
        Kind::FunctionCall
    }
}
