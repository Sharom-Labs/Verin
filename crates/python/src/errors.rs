//! Maps engine errors to the Python exception hierarchy in `cedar.errors`
//! (docs/design/errors.md). The classes are plain Python, so each can also
//! inherit the matching built-in.

use std::any::Any;

use cedar::{Error, ErrorKind, InterruptKind};
use pyo3::prelude::*;
use pyo3::sync::PyOnceLock;

use crate::expression::Expression;

/// The `cedar.errors` class for an error kind.
fn class_name(kind: &ErrorKind) -> &'static str {
    match kind {
        ErrorKind::Undefined { .. } => "Undefined",
        ErrorKind::NoLimit => "NoLimit",
        ErrorKind::SingularMatrix => "SingularMatrix",
        ErrorKind::NotDiagonalizable => "NotDiagonalizable",
        ErrorKind::SolutionNotFound => "SolutionNotFound",
        ErrorKind::IntegralNotFound => "IntegralNotFound",
        ErrorKind::RewriteNotFound => "RewriteNotFound",
        ErrorKind::LimitReached { interrupt, .. } => match interrupt.kind {
            InterruptKind::TimeLimit { .. } => "TimeLimitReached",
            InterruptKind::MemoryLimit { .. } | InterruptKind::EngineMemoryLimit { .. } => {
                "MemoryLimitReached"
            }
            InterruptKind::Cancelled => "Cancelled",
        },
        ErrorKind::PrecisionNotReached => "PrecisionNotReached",
        ErrorKind::InsufficientEvidence => "InsufficientEvidence",
        ErrorKind::NameConflict { .. } => "NameConflict",
        ErrorKind::WorkspaceMismatch => "WorkspaceMismatch",
        ErrorKind::StaleHandle => "StaleExpression",
        ErrorKind::ShapeMismatch => "ShapeMismatch",
        ErrorKind::NotPolynomial => "NotPolynomial",
        ErrorKind::InvalidArgument { .. } => "InvalidArgument",
        ErrorKind::UnknownName { .. } => "UnknownName",
        ErrorKind::ClaimRefuted { .. } => "ClaimRefuted",
        ErrorKind::Internal => "InternalError",
    }
}

fn errors_module(py: Python<'_>) -> PyResult<&Bound<'_, PyModule>> {
    static MODULE: PyOnceLock<Py<PyModule>> = PyOnceLock::new();
    MODULE
        .get_or_try_init(py, || Ok(py.import("cedar.errors")?.unbind()))
        .map(|module| module.bind(py))
}

/// The Python exception for an engine error, with its structured data as
/// attributes (`condition`, `name`, `suggestions`, `parameter`, `resume`).
pub(crate) fn to_python(py: Python<'_>, error: Error) -> PyErr {
    match build(py, error) {
        Ok(exception) => exception,
        Err(failure) => failure,
    }
}

fn build(py: Python<'_>, error: Error) -> PyResult<PyErr> {
    let Error { kind, message } = error;
    let exception = errors_module(py)?
        .getattr(class_name(&kind))?
        .call1((message,))?;
    match kind {
        ErrorKind::Undefined { condition } => {
            exception.setattr("condition", condition.map(Expression::from))?;
        }
        ErrorKind::NameConflict { name } => exception.setattr("name", name)?,
        ErrorKind::InvalidArgument { parameter } => exception.setattr("parameter", parameter)?,
        ErrorKind::UnknownName { name, suggestions } => {
            exception.setattr("name", name)?;
            exception.setattr("suggestions", suggestions)?;
        }
        // Lazy computations are not exposed yet, so there is nothing to resume.
        ErrorKind::LimitReached { .. } => exception.setattr("resume", py.None())?,
        ErrorKind::ClaimRefuted {
            claim,
            counterexample,
        } => {
            exception.setattr("claim", Expression::from(claim))?;
            exception.setattr("counterexample", counterexample.map(Expression::from))?;
        }
        _ => {}
    }
    Ok(PyErr::from_value(exception))
}

/// A panic inside the engine: a bug in Cedar, raised as `InternalError`.
pub(crate) fn internal(py: Python<'_>, panic: Box<dyn Any + Send>) -> PyErr {
    let detail = panic
        .downcast_ref::<&str>()
        .map(|s| s.to_string())
        .or_else(|| panic.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "unknown panic".to_string());
    to_python(
        py,
        Error::new(
            ErrorKind::Internal,
            format!("a bug in Cedar: {detail}; please report it"),
        ),
    )
}
