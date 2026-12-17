//! The one generic entry point the generated Python layer calls.

use pyo3::prelude::*;
use pyo3::types::PyTuple;

use crate::conversion::{self, Argument};
use crate::engine;

/// `_cedar.call(name, *arguments)`: calls a declared operation by exact
/// name. Arguments arrive in declaration order (the generated layer fills in
/// defaults); unknown names raise `UnknownName` with suggestions.
#[pyfunction(signature = (name, *arguments))]
pub(crate) fn call(
    py: Python<'_>,
    name: &str,
    arguments: &Bound<'_, PyTuple>,
) -> PyResult<Py<PyAny>> {
    let arguments = arguments
        .iter()
        .map(|argument| conversion::argument(&argument))
        .collect::<PyResult<Vec<Argument>>>()?;
    // Resolved before the engine call, so the name is not copied.
    let operation = engine::workspace().registry().operation(name);
    let unknown = operation.is_none().then(|| name.to_owned());
    let result = engine::run(py, move |ctx| {
        let values = arguments
            .into_iter()
            .map(|argument| argument.into_value(ctx))
            .collect::<Result<Vec<_>, _>>()?;
        match (operation, unknown) {
            (Some(operation), _) => ctx.call(operation, &values),
            // Raises with "did you mean" suggestions.
            (None, name) => ctx.call_named(&name.unwrap_or_default(), &values),
        }
    })?;
    conversion::to_python(py, result)
}
