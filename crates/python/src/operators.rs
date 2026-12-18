//! Binding for the fixed operator constructor and structural property.

use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use verin::{OperatorFromFormulaOptions, SetsOperations};

use crate::classes::{self, Kind, Operator};
use crate::conversion::Handle;
use crate::expression::Expression;
use crate::{engine, workspaces};

#[pymethods]
impl Operator {
    /// Builds a function-to-function operator from a unary formula. A
    /// Python callable is called once with a symbolic function argument.
    /// A unary Verin lambda is also accepted. Supply a name first to
    /// declare a named operator in the current workspace.
    #[staticmethod]
    #[pyo3(signature = (name=None, f=None))]
    fn from_formula(
        py: Python<'_>,
        name: Option<&Bound<'_, PyAny>>,
        f: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        let (label, formula) = match (name, f) {
            (Some(name), Some(f)) => (Some(name.extract::<String>()?), f),
            (Some(formula), None) | (None, Some(formula)) => (None, formula),
            (None, None) => return Err(PyTypeError::new_err("from_formula requires a formula")),
        };
        let workspace = workspaces::current(py)?;
        if let Ok(expression) = formula.cast::<Expression>() {
            let handle = Handle::of(expression.get(), &workspace);
            return engine::run_expression(py, &workspace, |ctx| {
                ctx.operator_from_formula(
                    handle.resolve(ctx)?,
                    OperatorFromFormulaOptions {
                        name: label,
                        ..Default::default()
                    },
                )
            });
        }
        let input = engine::run(py, &workspace, |ctx| ctx.slot(0))?;
        let input = classes::wrap(py, workspace.clone(), input, Kind::Function)?;
        let body = formula.call1((input,))?;
        let body = body.cast::<Expression>().map_err(|_| {
            PyTypeError::new_err("an operator formula must return a function expression")
        })?;
        let body = Handle::of(body.get(), &workspace);
        engine::run_expression(py, &workspace, |ctx| {
            let formula = ctx.lambda(1, body.resolve(ctx)?)?;
            ctx.operator_from_formula(
                formula,
                OperatorFromFormulaOptions {
                    name: label,
                    ..Default::default()
                },
            )
        })
    }
}
