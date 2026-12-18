//! Workspaces from Python: one default per process, and `with Workspace():`
//! for isolated ones.
//!
//! Every Python expression holds its workspace, so it keeps working (and
//! keeps the workspace alive) after the `with` block ends, and each call
//! runs in the workspace of its operands. The current workspace matters only
//! where a value is made from nothing: `Symbol`, `Integer`, parsing.
//!
//! Values without symbols (numbers, the standard sets, `Condition.true`)
//! mean the same in every workspace, so an operand of that kind from
//! another workspace is copied in instead of raising `WorkspaceMismatch`.
//! That is what lets `Symbol("t", domain=PositiveReals)` work inside a
//! `with Workspace():` block.

use std::sync::{Arc, LazyLock};

use pyo3::prelude::*;
use verin::{Ctx, Error, ErrorKind, Expr, NodeView, Workspace};

use crate::scopes;

/// The process-default workspace.
pub(crate) fn default() -> &'static Arc<Workspace> {
    static DEFAULT: LazyLock<Arc<Workspace>> = LazyLock::new(crate::storage::new_workspace);
    &DEFAULT
}

/// The workspace new values are made in on this thread or async task.
pub(crate) fn current(py: Python<'_>) -> PyResult<Arc<Workspace>> {
    Ok(scopes::workspace(py)?.unwrap_or_else(|| default().clone()))
}

/// An isolated workspace: `with Workspace():` makes new values there.
/// Values made inside keep working after the block ends.
#[pyclass(module = "verin", name = "Workspace", frozen)]
pub(crate) struct PythonWorkspace {
    inner: Arc<Workspace>,
}

#[pymethods]
impl PythonWorkspace {
    #[new]
    fn new() -> PythonWorkspace {
        PythonWorkspace {
            inner: crate::storage::new_workspace(),
        }
    }

    fn __enter__(slf: Py<Self>, py: Python<'_>) -> PyResult<Py<Self>> {
        scopes::enter_workspace(py, slf.get().inner.clone())?;
        Ok(slf)
    }

    #[pyo3(signature = (*_exception))]
    fn __exit__(
        &self,
        py: Python<'_>,
        _exception: &Bound<'_, pyo3::types::PyTuple>,
    ) -> PyResult<bool> {
        scopes::leave(py, scopes::Scope::Workspace)?;
        Ok(false)
    }
}

/// A handle from `source`, as a handle in `ctx`'s workspace: the same
/// value, rebuilt there. Raises `WorkspaceMismatch` if it has a symbol.
pub(crate) fn import(ctx: &Ctx<'_>, source: &Workspace, e: Expr) -> Result<Expr, Error> {
    source.run(ctx.settings().clone(), ctx.run(), |from| copy(from, ctx, e))
}

fn copy(from: &Ctx<'_>, to: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    to.check()?;
    let all = |arguments: &[Expr]| -> Result<Vec<Expr>, Error> {
        arguments.iter().map(|&a| copy(from, to, a)).collect()
    };
    match from.view(e)? {
        NodeView::Integer(value) => to.integer(value.clone()),
        NodeView::Rational(value) => to.rational(value.clone()),
        NodeView::Symbol(_) => Err(Error::new(
            ErrorKind::WorkspaceMismatch,
            "these values come from different workspaces, and a symbol belongs to the \
             workspace it was made in; make the symbol inside this workspace",
        )),
        NodeView::Function(function) => to.function_value(function),
        NodeView::Slot(index) => to.slot(index),
        NodeView::Operator { name, formula } => {
            let formula = copy(from, to, formula)?;
            to.restore_operator(name, formula)
        }
        NodeView::Lambda { arity, body } => {
            let body = copy(from, to, body)?;
            to.lambda(arity, body)
        }
        NodeView::Call {
            function,
            arguments,
        } => to.construct(function, &all(arguments)?),
        NodeView::Apply { head, arguments } => {
            let head = copy(from, to, head)?;
            to.apply(head, &all(arguments)?)
        }
        NodeView::Guarded { value, conditions } => {
            let value = copy(from, to, value)?;
            to.guarded(value, &all(conditions)?)
        }
        NodeView::Pending(_) => {
            let forced = from.force(e)?;
            copy(from, to, forced)
        }
    }
}
