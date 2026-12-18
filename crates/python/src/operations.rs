//! The one generic entry point the generated Python layer calls.

use pyo3::prelude::*;
use pyo3::types::{PyModule, PyTuple};
use verin::ParameterType;

use crate::conversion::{self, Argument, IntegerAs, Output};
use crate::{engine, workspaces};

/// `_verin.call(name, *arguments)`: calls a declared operation by exact
/// name. Arguments arrive in declaration order (the generated layer fills in
/// defaults); unknown names raise `UnknownName` with suggestions.
///
/// The call runs in the workspace of its first expression argument (the
/// current workspace if there is none). A Python `int` becomes what its
/// declared parameter expects: an Integer expression, or an exact integer
/// for an `Integer` parameter.
#[pyfunction(signature = (name, *arguments, budget=None))]
pub(crate) fn call(
    py: Python<'_>,
    name: &str,
    arguments: &Bound<'_, PyTuple>,
    budget: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyAny>> {
    invoke(py, name, arguments, false, conversion::call_budget(budget)?)
}

#[pyfunction(signature = (name, *arguments, budget=None))]
pub(crate) fn _defer(
    py: Python<'_>,
    name: &str,
    arguments: &Bound<'_, PyTuple>,
    budget: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyAny>> {
    invoke(py, name, arguments, true, conversion::call_budget(budget)?)
}

fn invoke(
    py: Python<'_>,
    name: &str,
    arguments: &Bound<'_, PyTuple>,
    defer: bool,
    budget: verin::CallBudget,
) -> PyResult<Py<PyAny>> {
    let declared =
        verin::operation_signature(name).map_or(&[][..], |signature| signature.parameters);
    let arguments = arguments
        .iter()
        .enumerate()
        .map(|(index, argument)| match declared.get(index) {
            Some(ParameterType::Budget | ParameterType::Optional(ParameterType::Budget)) => {
                conversion::budget(&argument)
            }
            Some(ParameterType::Cost | ParameterType::Optional(ParameterType::Cost))
                if argument.is_callable() =>
            {
                Ok(Argument::CostFunction(argument.unbind()))
            }
            Some(ParameterType::Optional(ParameterType::Mapping(
                ParameterType::Text,
                ParameterType::RewriteMethod,
            ))) => conversion::custom_methods(&argument),
            Some(ParameterType::DecimalLiteral) => conversion::literal_argument(&argument, false),
            Some(ParameterType::FloatInput) => conversion::literal_argument(&argument, true),
            Some(ParameterType::Optional(ParameterType::PatternMatch))
                if argument.is(py.get_type::<crate::classes::Matrix>()) =>
            {
                Ok(Argument::Function("matrix"))
            }
            Some(ParameterType::UnitTarget) => {
                const SYSTEMS: &[&str] = &["si", "imperial", "us_customary", "astronomical", "cgs"];
                if let Ok(module) = argument.cast::<PyModule>() {
                    let name = module.name()?;
                    let name = name.to_str()?;
                    if let Some(system) = name.strip_prefix("verin.units.")
                        && SYSTEMS.contains(&system)
                        && argument.is(py.import(name)?)
                    {
                        return Ok(Argument::Ready(verin::Value::Text(system.into())));
                    }
                }
                if argument.is_instance_of::<PyModule>() || argument.is_instance_of::<pyo3::types::PyString>() {
                    return Err(pyo3::exceptions::PyTypeError::new_err(
                        "use a unit expression or a units system module, such as units.si, as the target",
                    ));
                }
                conversion::argument(&argument)
            }
            _ => conversion::argument(&argument),
        })
        .collect::<PyResult<Vec<Argument>>>()?;
    let workspace = match arguments.iter().find_map(Argument::workspace) {
        _ if name == "polynomial_ring" => workspaces::current(py)?,
        Some(workspace) => workspace.clone(),
        None => workspaces::current(py)?,
    };
    // Looked up only when a Python int needs it.
    let integers: Vec<IntegerAs> = if arguments.iter().any(Argument::has_integer) {
        integer_parameters(name, arguments.len())
    } else {
        Vec::new()
    };
    // Resolved before the engine call, so the name is not copied.
    let operation = verin::registry().operation(name);
    let unknown = operation.is_none().then(|| name.to_owned());
    let home = workspace.clone();
    let result = engine::run(py, &workspace, move |ctx| {
        let values = arguments
            .into_iter()
            .enumerate()
            .map(|(index, argument)| {
                let integer = integers
                    .get(index)
                    .copied()
                    .unwrap_or(IntegerAs::Expression);
                argument.into_value(ctx, &home, integer)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let value = match (operation, unknown) {
            (Some(operation), _) if defer => {
                verin::Value::Expr(verin::defer_operation(ctx, operation, values, budget)?)
            }
            (Some(operation), _) => {
                match verin::run_observing_operation(ctx, operation, &values, budget)? {
                    verin::CallOutcome::Value(value) => value,
                    verin::CallOutcome::Incomplete(part)
                        if verin::operation_signature(ctx.registry().operation_name(operation))
                            .is_some_and(|signature| {
                                signature.result == verin::CallResultKind::Truth
                            }) =>
                    {
                        verin::Value::Truth(verin::Truth::UnknownWith(part))
                    }
                    verin::CallOutcome::Incomplete(part) => verin::Value::Expr(part),
                }
            }
            // Raises with "did you mean" suggestions.
            (None, name) => ctx.call_named(&name.unwrap_or_default(), &values)?,
        };
        Output::of(ctx, value)
    })?;
    result.into_python(py, &workspace)
}

/// What each of the first `count` parameters of `name` makes of an `int`,
/// from its declared type. An unknown name raises later, in the engine.
fn integer_parameters(name: &str, count: usize) -> Vec<IntegerAs> {
    let declared =
        verin::operation_signature(name).map_or(&[][..], |signature| signature.parameters);
    (0..count)
        .map(|index| match declared.get(index) {
            Some(kind) if takes_integer_values(*kind) => IntegerAs::Value,
            _ => IntegerAs::Expression,
        })
        .collect()
}

fn takes_integer_values(kind: ParameterType) -> bool {
    match kind {
        ParameterType::Integer | ParameterType::Budget | ParameterType::Cost => true,
        ParameterType::List(inner) | ParameterType::Optional(inner) => takes_integer_values(*inner),
        ParameterType::Mapping(from, to) => {
            takes_integer_values(*from) || takes_integer_values(*to)
        }
        _ => false,
    }
}
