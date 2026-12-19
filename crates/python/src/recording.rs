//! Binding views of the engine's recorded results and checks.

use std::sync::Arc;

use pyo3::prelude::*;
use verin::{EvidenceLevel, Value};
use verin_session::{RecordedStep, Recording};

use crate::{computation::PythonStep, conversion::Output, engine, expression::Expression};

#[pyclass(module = "verin._verin", name = "_Recording", frozen)]
pub(crate) struct PythonRecording(Arc<Recording>);

impl PythonRecording {
    pub(crate) fn new(recording: Arc<Recording>) -> Self {
        Self(recording)
    }
}

fn level_name(level: EvidenceLevel) -> &'static str {
    verin_session::settings::MINIMUM_EVIDENCE
        .iter()
        .find_map(|&(name, value)| (value == level).then_some(name))
        .expect("all evidence levels are declared")
}

#[pymethods]
impl PythonRecording {
    fn _trace(&self, py: Python<'_>, result: &Expression) -> PyResult<Py<PyAny>> {
        let workspace = &result.workspace;
        let result = result.handle;
        let steps = engine::run_unrecorded(py, workspace, |ctx| {
            self.0
                .trace(ctx, result)?
                .into_iter()
                .map(|step| PythonStep::of(ctx, step))
                .collect::<Result<Vec<_>, _>>()
        })?;
        let steps = steps
            .into_iter()
            .map(|step| step.into_python(py, workspace))
            .collect::<PyResult<Vec<_>>>()?;
        py.import("verin._reports")?
            .getattr("_RecordedSteps")?
            .call1((steps,))
            .map(Bound::unbind)
    }

    fn _certificate(&self, py: Python<'_>, result: &Expression) -> PyResult<Py<PyAny>> {
        let workspace = &result.workspace;
        let result = result.handle;
        engine::run_unrecorded(py, workspace, |ctx| {
            let cert = self.0.certificate(ctx, result)?;
            Output::of(ctx, Value::Certificate(Box::new(cert)))
        })?
        .into_python(py, workspace)
    }

    fn _certify(&self, py: Python<'_>, result: &Expression) -> PyResult<(Py<PyAny>, &'static str)> {
        let workspace = &result.workspace;
        let result = result.handle;
        let (cert, level) = engine::run_unrecorded(py, workspace, |ctx| {
            let (certificate, level) = self.0.certify(ctx, result)?;
            Ok((
                Output::of(ctx, Value::Certificate(Box::new(certificate)))?,
                level,
            ))
        })?;
        Ok((cert.into_python(py, workspace)?, level_name(level)))
    }
}

/// Keeps the actual step; it is not reconstructed from its display fields.
#[pyclass(module = "verin._verin", frozen)]
pub(crate) struct StepCheck {
    pub(crate) step: RecordedStep,
    pub(crate) workspace: Arc<crate::workspaces::Workspace>,
}

#[pymethods]
impl StepCheck {
    fn __call__(&self, py: Python<'_>) -> PyResult<&'static str> {
        engine::run_unrecorded(py, &self.workspace, |ctx| {
            verin_session::check_recorded_step(ctx, &self.step).map(level_name)
        })
    }
}

/// Run the whole scan within one time and memory limit.
#[pyfunction]
pub(crate) fn _first_refuted(
    py: Python<'_>,
    checks: Vec<Py<StepCheck>>,
) -> PyResult<Option<usize>> {
    let Some(first) = checks.first() else {
        return Ok(None);
    };
    let workspace = &first.get().workspace;
    if !checks
        .iter()
        .all(|check| Arc::ptr_eq(&check.get().workspace, workspace))
    {
        return Err(pyo3::exceptions::PyValueError::new_err(
            "all steps must belong to the same workspace",
        ));
    }
    engine::run_unrecorded(py, workspace, |ctx| {
        verin_session::first_refuted(ctx, checks.iter().map(|check| &check.get().step))
    })
}
