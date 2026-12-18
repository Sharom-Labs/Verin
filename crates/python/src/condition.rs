//! Native fast paths on `Condition`: `&`, `|`, `~`, and `bool`, which
//! raises (docs/design/construction-and-conditions.md).

use pyo3::prelude::*;
use pyo3::types::PyBool;
use verin::BuiltinFunction;

use crate::classes::Condition;
use crate::conversion::Handle;
use crate::expression::Expression;
use crate::{engine, errors};

/// The other operand of `&` or `|`: a condition. A Python `bool` gets a
/// teaching error, since it usually comes from `==` written instead of
/// `.equal_to(...)`.
fn other_condition(
    own: &Expression,
    other: &Bound<'_, PyAny>,
    operator: &str,
) -> PyResult<Option<Handle>> {
    if other.is_instance_of::<PyBool>() {
        return Err(errors::usage(
            other.py(),
            format!(
                "`{operator}` got a Python bool where a condition is expected; `==` compares \
                 structure and gives a bool, so write `a.equal_to(b)` for an equation"
            ),
        ));
    }
    Ok(other
        .cast::<Condition>()
        .ok()
        .map(|condition| Handle::of(condition.as_super().get(), &own.workspace)))
}

fn combine(
    slf: &Bound<'_, Condition>,
    other: &Bound<'_, PyAny>,
    function: BuiltinFunction,
    operator: &str,
    reflected: bool,
) -> PyResult<Py<PyAny>> {
    let py = slf.py();
    let own = slf.as_super().get();
    let Some(other) = other_condition(own, other, operator)? else {
        return Ok(py.NotImplemented());
    };
    let handle = own.handle;
    engine::run_expression_attached(py, &own.workspace, move |ctx| {
        let other = other.resolve(ctx)?;
        let arguments = if reflected {
            [other, handle]
        } else {
            [handle, other]
        };
        ctx.construct_builtin(function, &arguments)
    })
}

#[pymethods]
impl Condition {
    fn __and__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        combine(slf, other, BuiltinFunction::And, "&", false)
    }

    fn __rand__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        combine(slf, other, BuiltinFunction::And, "&", true)
    }

    fn __or__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        combine(slf, other, BuiltinFunction::Or, "|", false)
    }

    fn __ror__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        combine(slf, other, BuiltinFunction::Or, "|", true)
    }

    fn __invert__(slf: &Bound<'_, Self>) -> PyResult<Py<PyAny>> {
        let own = slf.as_super().get();
        let handle = own.handle;
        engine::run_expression_attached(slf.py(), &own.workspace, move |ctx| {
            ctx.construct_builtin(BuiltinFunction::Not, &[handle])
        })
    }

    /// Raises: a condition is not true or false by itself. Chained
    /// comparisons such as `0 < x < 1` raise here too; write
    /// `(0 < x) & (x < 1)`.
    fn __bool__(&self, py: Python<'_>) -> PyResult<bool> {
        Err(errors::usage(
            py,
            "a condition has no truth value by itself: ask `c.always()` (true for every \
             allowed value) or `c.sometimes()` (true for at least one); for a range, write \
             `(0 < x) & (x < 1)` instead of `0 < x < 1`"
                .to_owned(),
        ))
    }
}
