//! `with settings(...)` and `with Workspace():` scopes, per thread and per
//! async task.
//!
//! Each kind of scope is a stack kept in a `contextvars.ContextVar`, so
//! asyncio tasks and threads each see their own. The stack is a linked list
//! of [`ScopeNode`]s: entering sets the variable to a new node whose parent
//! is the old value, and leaving sets it back to the parent. No tokens are
//! kept, so one settings value can be entered by several threads at once.
//!
//! Each variable is created only on entering a scope of that kind. Calls
//! can take the defaults without a Python lookup until then.

use std::sync::Arc;

use pyo3::prelude::*;
use pyo3::sync::PyOnceLock;
use verin::Settings;
use verin_session::Recording;

use crate::workspaces::Workspace;

#[derive(Clone, Copy)]
pub(crate) enum Scope {
    Settings,
    Workspace,
}

/// One entered scope: the settings in effect inside it (already merged with
/// the enclosing ones), or its workspace.
#[pyclass(module = "verin._verin", frozen)]
pub(crate) struct ScopeNode {
    settings: Option<Arc<Settings>>,
    recording: Option<Arc<Recording>>,
    workspace: Option<Arc<Workspace>>,
    parent: Py<PyAny>,
}

fn variable(scope: Scope) -> (&'static PyOnceLock<Py<PyAny>>, &'static str) {
    static SETTINGS: PyOnceLock<Py<PyAny>> = PyOnceLock::new();
    static WORKSPACE: PyOnceLock<Py<PyAny>> = PyOnceLock::new();
    match scope {
        Scope::Settings => (&SETTINGS, "verin.settings"),
        Scope::Workspace => (&WORKSPACE, "verin.workspace"),
    }
}

fn enter_variable(py: Python<'_>, scope: Scope) -> PyResult<&Bound<'_, PyAny>> {
    let (cell, name) = variable(scope);
    cell.get_or_try_init(py, || {
        let class = py.import("contextvars")?.getattr("ContextVar")?;
        let keywords = pyo3::types::PyDict::new(py);
        keywords.set_item("default", py.None())?;
        Ok(class.call((name,), Some(&keywords))?.unbind())
    })
    .map(|variable| variable.bind(py))
}

fn top(py: Python<'_>, scope: Scope) -> PyResult<Option<Bound<'_, ScopeNode>>> {
    let Some(var) = variable(scope).0.get(py) else {
        return Ok(None);
    };
    let value = var.bind(py).call_method0(pyo3::intern!(py, "get"))?;
    Ok(value.cast_into::<ScopeNode>().ok())
}

/// Enters a settings scope with `settings` (already merged).
pub(crate) fn enter_settings(
    py: Python<'_>,
    settings: Arc<Settings>,
    recording: Option<Arc<Recording>>,
) -> PyResult<()> {
    enter(py, Scope::Settings, Some(settings), recording, None)
}

pub(crate) fn enter_workspace(py: Python<'_>, workspace: Arc<Workspace>) -> PyResult<()> {
    enter(py, Scope::Workspace, None, None, Some(workspace))
}

fn enter(
    py: Python<'_>,
    scope: Scope,
    settings: Option<Arc<Settings>>,
    recording: Option<Arc<Recording>>,
    workspace: Option<Arc<Workspace>>,
) -> PyResult<()> {
    let variable = enter_variable(py, scope)?;
    let parent = variable.call_method0(pyo3::intern!(py, "get"))?.unbind();
    let node = ScopeNode {
        settings,
        recording,
        workspace,
        parent,
    };
    variable.call_method1(pyo3::intern!(py, "set"), (node,))?;
    Ok(())
}

/// Leaves the innermost scope of this kind.
pub(crate) fn leave(py: Python<'_>, scope: Scope) -> PyResult<()> {
    let Some(variable) = variable(scope).0.get(py).map(|var| var.bind(py)) else {
        return Ok(());
    };
    let current = variable.call_method0(pyo3::intern!(py, "get"))?;
    let parent = match current.cast::<ScopeNode>() {
        Ok(node) => node.get().parent.clone_ref(py),
        Err(_) => py.None(),
    };
    variable.call_method1(pyo3::intern!(py, "set"), (parent,))?;
    Ok(())
}

/// Settings and recorder of the innermost settings scope.
pub(crate) fn settings(py: Python<'_>) -> PyResult<Option<crate::settings::Active>> {
    Ok(top(py, Scope::Settings)?.and_then(|node| {
        let node = node.get();
        Some(crate::settings::Active {
            settings: node.settings.clone()?,
            recording: node.recording.clone(),
        })
    }))
}

/// The workspace of the innermost workspace scope, if any.
pub(crate) fn workspace(py: Python<'_>) -> PyResult<Option<Arc<Workspace>>> {
    Ok(top(py, Scope::Workspace)?.and_then(|node| node.get().workspace.clone()))
}
