//! `settings(...)`: an immutable value naming some settings, entered with
//! `with`. Settings exist only as scopes (there is no global layer); a scope
//! changes only the settings it names, so nested scopes combine.

use std::sync::{Arc, LazyLock};
use std::time::Duration;

use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyFloat, PyInt};
use verin::{Error, ErrorKind, Settings};
use verin_session::Recording;

use crate::{errors, scopes};

/// The settings outside every scope.
pub(crate) fn defaults() -> &'static Arc<Settings> {
    static DEFAULTS: LazyLock<Arc<Settings>> = LazyLock::new(|| Arc::new(Settings::default()));
    &DEFAULTS
}

pub(crate) struct Active {
    pub(crate) settings: Arc<Settings>,
    pub(crate) recording: Option<Arc<Recording>>,
}

/// The settings in effect for the calling thread or async task.
#[inline]
pub(crate) fn active(py: Python<'_>) -> PyResult<Active> {
    if scopes::used()
        && let Some(active) = scopes::settings(py)?
    {
        return Ok(active);
    }
    Ok(Active {
        settings: defaults().clone(),
        recording: None,
    })
}

pub(crate) fn current(py: Python<'_>) -> PyResult<Arc<Settings>> {
    Ok(active(py)?.settings)
}

use verin_session::settings::*;
include!("generated/settings.rs");

/// Settings for a `with` block, made by `settings(...)`. Immutable: the
/// same value can be entered any number of times, from any thread.
#[pyclass(module = "verin", name = "Settings", frozen)]
pub(crate) struct PythonSettings {
    changes: Changes,
    /// The arguments as given, for `repr`.
    text: String,
    scope_recording: Option<Arc<Recording>>,
}

#[pymethods]
impl PythonSettings {
    fn __enter__(slf: Py<Self>, py: Python<'_>) -> PyResult<Py<Self>> {
        let parent = active(py)?;
        let template = slf.get();
        let merged = template.changes.apply(&parent.settings);
        let recording = match template.changes.recording {
            Some(true) => Some(Arc::new(Recording::new())),
            Some(false) => None,
            None => parent.recording,
        };
        let entered = if recording.is_some() || template.scope_recording.is_some() {
            Py::new(
                py,
                Self {
                    changes: template.changes.clone(),
                    text: template.text.clone(),
                    scope_recording: recording.clone(),
                },
            )?
        } else {
            slf
        };
        scopes::enter_settings(py, Arc::new(merged), recording)?;
        Ok(entered)
    }

    #[pyo3(signature = (*_exception))]
    fn __exit__(
        &self,
        py: Python<'_>,
        _exception: &Bound<'_, pyo3::types::PyTuple>,
    ) -> PyResult<bool> {
        scopes::leave(py, scopes::Scope::Settings)?;
        Ok(false)
    }

    /// The recording owned by this entered scope, or None when it was off.
    #[getter]
    fn recording(&self) -> Option<crate::recording::PythonRecording> {
        self.scope_recording
            .clone()
            .map(crate::recording::PythonRecording::new)
    }

    fn __repr__(&self) -> String {
        format!("settings({})", self.text)
    }
}

/// A positive Python `int` (not a `bool`).
fn positive(object: &Bound<'_, PyAny>, parameter: &str) -> PyResult<u64> {
    if !object.is_instance_of::<PyInt>() || object.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!(
            "{parameter} must be an int, not {}",
            object.get_type().name()?
        )));
    }
    match object.extract::<u64>() {
        Ok(value) if value > 0 => Ok(value),
        _ => Err(PyValueError::new_err(format!(
            "{parameter} must be positive, not {}",
            object.repr()?
        ))),
    }
}

/// Seconds as an `int` or `float`, or a `datetime.timedelta`.
fn duration(object: &Bound<'_, PyAny>) -> PyResult<Duration> {
    let seconds: f64 = if object.is_instance_of::<PyFloat>()
        || (object.is_instance_of::<PyInt>() && !object.is_instance_of::<PyBool>())
    {
        object.extract()?
    } else if object.hasattr("total_seconds")? {
        object.call_method0("total_seconds")?.extract()?
    } else {
        return Err(PyTypeError::new_err(format!(
            "time_limit must be seconds (an int or float) or a timedelta, not {}",
            object.get_type().name()?
        )));
    };
    Duration::try_from_secs_f64(seconds)
        .ok()
        .filter(|limit| !limit.is_zero())
        .ok_or_else(|| {
            PyValueError::new_err(format!(
                "time_limit must be a positive number of seconds, not {seconds}"
            ))
        })
}

/// One of `choices` by exact name; a misspelling raises `UnknownName` with
/// the closest names.
fn exact<T: Copy>(
    py: Python<'_>,
    parameter: &str,
    name: &str,
    choices: &[(&str, T)],
) -> PyResult<T> {
    if let Some((_, value)) = choices.iter().find(|(choice, _)| *choice == name) {
        return Ok(*value);
    }
    let names: Vec<&str> = choices.iter().map(|(choice, _)| *choice).collect();
    let suggestions = crate::suggest::closest(name, &names);
    let hint = match suggestions.as_slice() {
        [] => String::new(),
        [only] => format!("did you mean '{only}'? "),
        several => format!("did you mean one of {}? ", several.join(", ")),
    };
    Err(errors::to_python(
        py,
        Error::new(
            ErrorKind::UnknownName {
                name: name.to_owned(),
                suggestions,
            },
            format!(
                "there is no {parameter} named '{name}'; {hint}the choices are {}",
                names.join(", ")
            ),
        ),
    ))
}
