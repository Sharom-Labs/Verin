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

use std::ops::Deref;
use std::sync::{Arc, LazyLock, RwLock, RwLockReadGuard};

use pyo3::prelude::*;
use verin::{Ctx, Error, ErrorKind, Expr, IdMap, NodeView};

use crate::scopes;

/// A Python workspace outlives its generations. Calls hold a read lock;
/// restart is nonblocking and replaces the store only between calls.
pub(crate) struct Generation {
    workspace: Arc<verin::Workspace>,
    epoch: u16,
}

impl Deref for Generation {
    type Target = verin::Workspace;

    fn deref(&self) -> &Self::Target {
        &self.workspace
    }
}

pub(crate) struct Workspace(RwLock<Generation>);

impl Workspace {
    pub(crate) fn new(workspace: verin::Workspace) -> Self {
        Self(RwLock::new(Generation {
            workspace: Arc::new(workspace),
            epoch: 0,
        }))
    }

    pub(crate) fn read(&self) -> RwLockReadGuard<'_, Generation> {
        // Only restart writes, and never waits for a reader. Nested and
        // cross-workspace reads cannot queue behind a waiting writer.
        self.0
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    pub(crate) fn computation_workspace(&self) -> Arc<verin::Workspace> {
        self.read().workspace.clone()
    }

    fn restart(&self) -> Result<(), Error> {
        let invalid = |message| {
            Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "workspace".into(),
                },
                message,
            )
        };
        let mut generation = self
            .0
            .try_write()
            .map_err(|_| invalid("finish the active workspace call before restart"))?;
        let epoch = generation
            .epoch
            .checked_add(1)
            .ok_or_else(|| invalid("generation exhausted; create a new workspace"))?;
        Arc::get_mut(&mut generation.workspace)
            .ok_or_else(|| invalid("finish or close the stepped computation before restart"))?
            .restart();
        generation.epoch = epoch;
        Ok(())
    }
}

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

    /// Discards this workspace's values and symbol definitions. Old values
    /// raise StaleExpression; an active call must finish before restart.
    fn _restart(&self, py: Python<'_>) -> PyResult<()> {
        self.inner
            .restart()
            .map_err(|error| crate::errors::to_python(py, error))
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
    source
        .read()
        .run(ctx.settings().clone(), ctx.run(), |from| {
            Copy {
                from,
                to: ctx,
                done: IdMap::default(),
            }
            .copy(e)
        })
}

struct Copy<'a, 'f, 't> {
    from: &'a Ctx<'f>,
    to: &'a Ctx<'t>,
    done: IdMap<Expr, Expr>,
}

impl Copy<'_, '_, '_> {
    fn copy(&mut self, e: Expr) -> Result<Expr, Error> {
        if let Some(&done) = self.done.get(&e) {
            return Ok(done);
        }
        let (from, to) = (self.from, self.to);
        to.check()?;
        let result = match from.view(e)? {
            NodeView::Integer(value) => to.integer(value.clone())?,
            NodeView::Rational(value) => to.rational(value.clone())?,
            NodeView::Symbol(_) => {
                return Err(Error::new(
                    ErrorKind::WorkspaceMismatch,
                    "these values come from different workspaces, and a symbol belongs to the \
                     workspace it was made in; make the symbol inside this workspace",
                ));
            }
            NodeView::Function(function) => to.function_value(function)?,
            NodeView::Slot(index) => to.slot(index)?,
            NodeView::Operator { name, formula } => {
                to.restore_operator(name, self.copy(formula)?)?
            }
            NodeView::Lambda { arity, body } => to.lambda(arity, self.copy(body)?)?,
            NodeView::Call {
                function,
                arguments,
            } => to.construct(function, &self.all(arguments)?)?,
            NodeView::Apply { head, arguments } => {
                let head = self.copy(head)?;
                to.apply(head, &self.all(arguments)?)?
            }
            NodeView::Guarded { value, conditions } => {
                let value = self.copy(value)?;
                to.guarded(value, &self.all(conditions)?)?
            }
            NodeView::Pending(_) => self.copy(from.force(e)?)?,
        };
        self.done.insert(e, result);
        Ok(result)
    }

    fn all(&mut self, arguments: &[Expr]) -> Result<Vec<Expr>, Error> {
        arguments.iter().map(|&a| self.copy(a)).collect()
    }
}
