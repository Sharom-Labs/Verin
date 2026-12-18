//! Maps engine errors to the Python exception hierarchy in `verin.errors`
//! (docs/design/errors.md). The classes are plain Python, so each can also
//! inherit the matching built-in.

use std::sync::Arc;

use pyo3::prelude::*;
use pyo3::sync::PyOnceLock;
use verin::{Error, ErrorKind, InterruptKind};

use crate::classes::{self, Kind};
use crate::workspaces;
use crate::workspaces::Workspace;

/// The `verin.errors` class for an error kind.
fn class_name(kind: &ErrorKind) -> &'static str {
    match kind {
        ErrorKind::Undefined { .. } => "Undefined",
        ErrorKind::SingularMatrix => "SingularMatrix",
        ErrorKind::NotDiagonalizable => "NotDiagonalizable",
        ErrorKind::SolutionNotFound => "SolutionNotFound",
        ErrorKind::IntegralNotFound => "IntegralNotFound",
        ErrorKind::RewriteNotFound => "RewriteNotFound",
        ErrorKind::PrecisionNotReached => "PrecisionNotReached",
        ErrorKind::InsufficientEvidence => "InsufficientEvidence",
        ErrorKind::NameConflict { .. } => "NameConflict",
        ErrorKind::WorkspaceMismatch => "WorkspaceMismatch",
        ErrorKind::StaleHandle => "StaleExpression",
        ErrorKind::ShapeMismatch => "ShapeMismatch",
        ErrorKind::NotPolynomial => "NotPolynomial",
        ErrorKind::InvalidArgument { parameter } if parameter == "solution" => "SolutionShapeError",
        ErrorKind::InvalidArgument { .. } => "InvalidArgument",
        ErrorKind::UnknownName { .. } => "UnknownName",
        ErrorKind::ClaimRefuted { .. } => "ClaimRefuted",
        ErrorKind::Internal => "InternalError",
        other => match other
            .interruption()
            .expect("error kind must have a binding translation")
            .kind
        {
            InterruptKind::TimeLimit { .. } => "TimeLimitReached",
            InterruptKind::MemoryLimit { .. } | InterruptKind::EngineMemoryLimit { .. } => {
                "MemoryLimitReached"
            }
            InterruptKind::Cancelled => "Cancelled",
        },
    }
}

fn errors_module(py: Python<'_>) -> PyResult<&Bound<'_, PyModule>> {
    static MODULE: PyOnceLock<Py<PyModule>> = PyOnceLock::new();
    MODULE
        .get_or_try_init(py, || Ok(py.import("verin.errors")?.unbind()))
        .map(|module| module.bind(py))
}

/// The Python exception for an engine error, with its structured data as
/// attributes (`condition`, `name`, `suggestions`, `parameter`, `resume`).
/// Expressions in the error belong to the default workspace; see
/// [`to_python_in`].
pub(crate) fn to_python(py: Python<'_>, error: Error) -> PyErr {
    to_python_in(py, error, workspaces::default())
}

/// Like [`to_python`], for an error from a call in `workspace`.
pub(crate) fn to_python_in(py: Python<'_>, error: Error, workspace: &Arc<Workspace>) -> PyErr {
    match build(py, error, workspace) {
        Ok(exception) => exception,
        Err(failure) => failure,
    }
}

fn build(py: Python<'_>, error: Error, workspace: &Arc<Workspace>) -> PyResult<PyErr> {
    let expression = |handle, kind| classes::wrap(py, workspace.clone(), handle, kind);
    let Error { kind, message } = error;
    let exception = errors_module(py)?
        .getattr(class_name(&kind))?
        .call1((message,))?;
    match kind {
        ErrorKind::Undefined { condition } => {
            let condition = condition
                .map(|condition| expression(condition, Kind::Condition))
                .transpose()?;
            exception.setattr("condition", condition)?;
        }
        ErrorKind::NameConflict { name } => exception.setattr("name", name)?,
        ErrorKind::InvalidArgument { parameter } => exception.setattr("parameter", parameter)?,
        ErrorKind::UnknownName { name, suggestions } => {
            exception.setattr("name", name)?;
            exception.setattr("suggestions", suggestions)?;
        }
        // Lazy computations are not exposed yet, so there is nothing to resume.
        ref kind if kind.interruption().is_some() => exception.setattr("resume", py.None())?,
        ErrorKind::ClaimRefuted {
            claim,
            counterexample,
        } => {
            exception.setattr("claim", expression(claim, Kind::Condition)?)?;
            let counterexample = counterexample
                .map(|value| expression(value, Kind::Expression))
                .transpose()?;
            exception.setattr("counterexample", counterexample)?;
        }
        _ => {}
    }
    Ok(PyErr::from_value(exception))
}

/// A panic inside the engine: a bug in Verin, raised as `InternalError`
/// with the panic's message and location.
pub(crate) fn internal(py: Python<'_>, detail: String) -> PyErr {
    to_python(
        py,
        Error::new(
            ErrorKind::Internal,
            format!("a bug in Verin: {detail}; please report it"),
        ),
    )
}

/// A `UsageError` raised by the binding itself, such as for a Python `bool`
/// where a condition is expected.
pub(crate) fn usage(py: Python<'_>, message: String) -> PyErr {
    match errors_module(py).and_then(|module| module.getattr("UsageError")?.call1((message,))) {
        Ok(exception) => PyErr::from_value(exception),
        Err(failure) => failure,
    }
}
