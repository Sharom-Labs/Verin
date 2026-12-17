//! `settings(...)`: an immutable value naming some settings, entered with
//! `with`. Settings exist only as scopes (there is no global layer); a scope
//! changes only the settings it names, so nested scopes combine.

use std::sync::{Arc, LazyLock};
use std::time::Duration;

use cedar::{Error, ErrorKind, EvidenceLevel, Rounding, Settings};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyFloat, PyInt};

use crate::{errors, scopes};

/// The settings outside every scope.
pub(crate) fn defaults() -> &'static Arc<Settings> {
    static DEFAULTS: LazyLock<Arc<Settings>> = LazyLock::new(|| Arc::new(Settings::default()));
    &DEFAULTS
}

/// The settings in effect for the calling thread or async task.
#[inline]
pub(crate) fn current(py: Python<'_>) -> PyResult<Arc<Settings>> {
    if !scopes::used() {
        return Ok(defaults().clone());
    }
    Ok(scopes::settings(py)?.unwrap_or_else(|| defaults().clone()))
}

const ROUNDINGS: &[(&str, Rounding)] = &[
    ("nearest", Rounding::Nearest),
    ("toward_zero", Rounding::TowardZero),
    ("toward_positive_infinity", Rounding::TowardPositiveInfinity),
    ("toward_negative_infinity", Rounding::TowardNegativeInfinity),
];

const EVIDENCE: &[(&str, EvidenceLevel)] = &[
    ("lean_certified", EvidenceLevel::LeanCertified),
    ("cedar_proved", EvidenceLevel::CedarProved),
    ("numerically_checked", EvidenceLevel::NumericallyChecked),
    ("inconclusive", EvidenceLevel::Inconclusive),
    ("unsupported", EvidenceLevel::Unsupported),
    ("failed", EvidenceLevel::Failed),
];

/// The settings a scope changes; `None` keeps the enclosing value.
#[derive(Clone, Debug, Default)]
struct Changes {
    precision_bits: Option<u32>,
    rounding: Option<Rounding>,
    time_limit: Option<Duration>,
    memory_limit: Option<u64>,
    memory_limit_engine: Option<u64>,
    threads: Option<usize>,
    recording: Option<bool>,
    minimum_evidence: Option<EvidenceLevel>,
}

impl Changes {
    fn apply(&self, base: &Settings) -> Settings {
        let mut settings = base.clone();
        if let Some(bits) = self.precision_bits {
            settings.precision_bits = bits;
        }
        if let Some(rounding) = self.rounding {
            settings.rounding = rounding;
        }
        if let Some(limit) = self.time_limit {
            settings.time_limit = Some(limit);
        }
        if let Some(limit) = self.memory_limit {
            settings.memory_limit = Some(limit);
        }
        if let Some(limit) = self.memory_limit_engine {
            settings.memory_limit_engine = Some(limit);
        }
        if let Some(threads) = self.threads {
            settings.threads = threads;
        }
        if let Some(recording) = self.recording {
            settings.recording = recording;
        }
        if let Some(level) = self.minimum_evidence {
            settings.minimum_evidence = Some(level);
        }
        settings
    }
}

/// Settings for a `with` block, made by `settings(...)`. Immutable: the
/// same value can be entered any number of times, from any thread.
#[pyclass(module = "cedar", name = "Settings", frozen)]
pub(crate) struct PythonSettings {
    changes: Changes,
    /// The arguments as given, for `repr`.
    text: String,
}

#[pymethods]
impl PythonSettings {
    fn __enter__(slf: Py<Self>, py: Python<'_>) -> PyResult<Py<Self>> {
        let merged = slf.get().changes.apply(current(py)?.as_ref());
        scopes::enter_settings(py, Arc::new(merged))?;
        Ok(slf)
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

    fn __repr__(&self) -> String {
        format!("settings({})", self.text)
    }
}

/// `settings(*, digits=None, bits=None, rounding=None, time_limit=None,
/// memory_limit=None, memory_limit_engine=None, threads=None, recording=None,
/// minimum_evidence=None)`: the named settings, for `with`. `time_limit` is
/// in seconds (or a `timedelta`), memory limits in bytes.
#[pyfunction]
#[pyo3(signature = (
    *,
    digits=None,
    bits=None,
    rounding=None,
    time_limit=None,
    memory_limit=None,
    memory_limit_engine=None,
    threads=None,
    recording=None,
    minimum_evidence=None,
))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn settings(
    py: Python<'_>,
    digits: Option<&Bound<'_, PyAny>>,
    bits: Option<&Bound<'_, PyAny>>,
    rounding: Option<&str>,
    time_limit: Option<&Bound<'_, PyAny>>,
    memory_limit: Option<&Bound<'_, PyAny>>,
    memory_limit_engine: Option<&Bound<'_, PyAny>>,
    threads: Option<&Bound<'_, PyAny>>,
    recording: Option<bool>,
    minimum_evidence: Option<&str>,
) -> PyResult<PythonSettings> {
    let mut changes = Changes::default();
    let mut text = Vec::new();
    if digits.is_some() && bits.is_some() {
        return Err(PyValueError::new_err(
            "give digits or bits, not both: bits = digits × log2(10)",
        ));
    }
    if let Some(digits) = digits {
        let digits = positive(digits, "digits")?;
        // Enough bits for `digits` decimal digits: ceil(digits × log2 10).
        let bits = (digits as f64 * std::f64::consts::LOG2_10).ceil();
        changes.precision_bits = Some(bits.min(u32::MAX as f64) as u32);
        text.push(format!("digits={digits}"));
    }
    if let Some(bits) = bits {
        let bits = positive(bits, "bits")?;
        changes.precision_bits = Some(u32::try_from(bits).unwrap_or(u32::MAX));
        text.push(format!("bits={bits}"));
    }
    if let Some(name) = rounding {
        changes.rounding = Some(exact(py, "rounding", name, ROUNDINGS)?);
        text.push(format!("rounding={name:?}"));
    }
    if let Some(limit) = time_limit {
        changes.time_limit = Some(duration(limit)?);
        text.push(format!("time_limit={}", limit.repr()?));
    }
    if let Some(limit) = memory_limit {
        changes.memory_limit = Some(positive(limit, "memory_limit")?);
        text.push(format!("memory_limit={}", limit.repr()?));
    }
    if let Some(limit) = memory_limit_engine {
        changes.memory_limit_engine = Some(positive(limit, "memory_limit_engine")?);
        text.push(format!("memory_limit_engine={}", limit.repr()?));
    }
    if let Some(threads) = threads {
        let count = positive(threads, "threads")?;
        changes.threads = Some(usize::try_from(count).unwrap_or(usize::MAX));
        text.push(format!("threads={count}"));
    }
    if let Some(recording) = recording {
        changes.recording = Some(recording);
        text.push(format!(
            "recording={}",
            if recording { "True" } else { "False" }
        ));
    }
    if let Some(name) = minimum_evidence {
        changes.minimum_evidence = Some(exact(py, "minimum_evidence", name, EVIDENCE)?);
        text.push(format!("minimum_evidence={name:?}"));
    }
    Ok(PythonSettings {
        changes,
        text: text.join(", "),
    })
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
