//! Binding for the fixed operator constructor and structural property.

use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use verin::{Ctx, Error, Expr, OperatorFromFormulaOptions, SetsOperations};

use crate::classes::{self, Kind, Operator};
use crate::conversion::Handle;
use crate::expression::Expression;
use crate::thread::STATE;
use crate::{engine, workspaces};

/// A Python formula being called, until dropped. `outer` formulas are
/// being called around it; their inputs are the slots below its own, so
/// that the formula can mention them.
struct FormulaCall {
    outer: u32,
}

impl FormulaCall {
    fn enter() -> FormulaCall {
        STATE.with(|state| {
            let outer = state.formulas.get();
            state.formulas.set(outer + 1);
            FormulaCall { outer }
        })
    }
}

impl Drop for FormulaCall {
    fn drop(&mut self) {
        STATE.with(|state| state.formulas.set(self.outer));
    }
}

/// The lambda whose parameter is the slot `outer` of `body`. The slots
/// below it belong to the formulas around this one and move past it.
fn close_formula(ctx: &Ctx<'_>, body: Expr, outer: u32) -> Result<Expr, Error> {
    if outer == 0 {
        return ctx.lambda(1, body);
    }
    let slots = (1..=outer)
        .chain([0])
        .map(|slot| ctx.slot(slot))
        .collect::<Result<Vec<_>, _>>()?;
    ctx.lambda(1, ctx.instantiate_body(body, &slots)?)
}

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
        let call = FormulaCall::enter();
        let outer = call.outer;
        let input = engine::run(py, &workspace, |ctx| ctx.slot(outer))?;
        let input = classes::wrap(py, workspace.clone(), input, Kind::Function)?;
        let body = formula.call1((input,))?;
        drop(call);
        let body = body.cast::<Expression>().map_err(|_| {
            PyTypeError::new_err("an operator formula must return a function expression")
        })?;
        let body = Handle::of(body.get(), &workspace);
        engine::run_expression(py, &workspace, |ctx| {
            let formula = close_formula(ctx, body.resolve(ctx)?, outer)?;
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
