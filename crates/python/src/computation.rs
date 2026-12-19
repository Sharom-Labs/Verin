//! The Python iterator over the same paused session used by the C API.

use std::sync::{Arc, Mutex};

use pyo3::prelude::*;
use pyo3::types::PyTuple;
use verin::{Ctx, Error, ErrorKind, Expr, Value};
use verin_session::{Advance, RecordedStep};

use crate::{conversion::Output, engine, expression::Expression, workspaces::Workspace};

#[pyclass(module = "verin._verin", name = "_StepIterator", frozen)]
pub(crate) struct StepIterator {
    workspace: Arc<Workspace>,
    pending: Expr,
    budget: verin::CallBudget,
    session: Mutex<Option<verin_session::Session>>,
}

impl StepIterator {
    pub(crate) fn new(expression: &Expression, budget: verin::CallBudget) -> Self {
        Self {
            workspace: expression.workspace.clone(),
            pending: expression.handle,
            budget,
            session: Mutex::new(Some(Default::default())),
        }
    }
}

#[pymethods]
impl StepIterator {
    fn __iter__(slf: Py<Self>) -> Py<Self> {
        slf
    }

    fn __next__(&self, py: Python<'_>) -> PyResult<Option<Py<PyAny>>> {
        let next = engine::run(py, &self.workspace, |ctx| {
            let mut session = self.session.try_lock().map_err(|_| {
                Error::new(
                    ErrorKind::InvalidArgument {
                        parameter: "iterator".into(),
                    },
                    "finish the active step before advancing this iterator",
                )
            })?;
            let Some(current) = session.as_mut() else {
                return Ok(None);
            };
            let workspace = self.workspace.computation_workspace();
            let next = current.run(ctx, |ctx, current| {
                ctx.with_call_budget(self.budget.time, self.budget.memory, |inner| {
                    current.advance(inner, &workspace, self.pending)
                })
            });
            match next.and_then(|advance| match advance {
                Advance::Step(step) => PythonStep::of(ctx, *step).map(Some),
                Advance::Result(_) => Ok(None),
            }) {
                Ok(Some(step)) => Ok(Some(step)),
                result => {
                    *session = None;
                    result
                }
            }
        })?;
        next.map(|step| step.into_python(py, &self.workspace))
            .transpose()
    }
}

impl Drop for StepIterator {
    fn drop(&mut self) {
        let session = self
            .session
            .get_mut()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .take();
        // Dropping the session joins the worker. A Python cost function may
        // still be returning; never hold the GIL while waiting for it.
        let mut session = session;
        Python::try_attach(|py| py.detach(|| drop(session.take())));
    }
}

fn field<'a>(record: &'a Value, name: &str) -> Option<&'a Value> {
    let Value::List(pairs) = record else {
        return None;
    };
    pairs.iter().find_map(|item| match item {
        Value::List(items) => match items.as_slice() {
            [Value::Text(key), value] if key == name => Some(value),
            _ => None,
        },
        _ => None,
    })
}

pub(crate) struct PythonStep {
    step: RecordedStep,
    method: String,
    rule: Option<String>,
    before: Option<Output>,
    after: Option<Output>,
    conditions: Vec<Output>,
}

impl PythonStep {
    pub(crate) fn of(ctx: &Ctx<'_>, step: RecordedStep) -> Result<Self, Error> {
        ctx.check()?;
        let record = &verin_session::step(ctx, &step)?;
        let text = |value: Option<&Value>| match value {
            Some(Value::Text(s)) => Some(s.clone()),
            _ => None,
        };
        let function = field(record, "function").and_then(|v| field(v, "name"));
        let method = text(field(record, "operation"))
            .or_else(|| text(function))
            .ok_or_else(|| {
                Error::new(
                    ErrorKind::Internal,
                    "a step has no operation or construction",
                )
            })?;
        let expr = |v: Option<&Value>| match v {
            Some(Value::Expr(e)) => Output::of(ctx, Value::Expr(*e)).map(Some),
            _ => Ok(None),
        };
        let before = match field(record, "inputs").or_else(|| field(record, "arguments")) {
            Some(Value::List(values)) => {
                expr(values.iter().find(|item| matches!(item, Value::Expr(_))))?
            }
            _ => None,
        };
        let after = expr(field(record, "output"))?;
        let conditions = match field(record, "conditions") {
            Some(Value::List(values)) => values
                .iter()
                .cloned()
                .map(|v| Output::of(ctx, v))
                .collect::<Result<_, _>>()?,
            _ => Vec::new(),
        };
        Ok(Self {
            step,
            method,
            rule: text(field(record, "rule")),
            before,
            after,
            conditions,
        })
    }

    pub(crate) fn into_python(
        self,
        py: Python<'_>,
        workspace: &Arc<Workspace>,
    ) -> PyResult<Py<PyAny>> {
        let wrap = |value: Option<Output>| value.map(|v| v.into_python(py, workspace)).transpose();
        let conditions = self
            .conditions
            .into_iter()
            .map(|v| v.into_python(py, workspace))
            .collect::<PyResult<Vec<_>>>()?;
        // The generic recorder does not measure per-step size or time and
        // does not claim evidence. Specialized reports can supply these.
        py.import("verin._reports")?
            .getattr("_recorded_step")?
            .call1((
                self.method,
                self.rule,
                wrap(self.before)?,
                wrap(self.after)?,
                py.None(),
                py.None(),
                py.None(),
                true,
                PyTuple::new(py, conditions)?,
                py.None(),
                Py::new(
                    py,
                    crate::recording::StepCheck {
                        step: self.step,
                        workspace: workspace.clone(),
                    },
                )?,
            ))
            .map(Bound::unbind)
    }
}
