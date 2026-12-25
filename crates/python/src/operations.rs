//! The one generic entry point the generated Python layer calls.

use std::collections::HashMap;
use std::sync::{LazyLock, OnceLock};

use pyo3::prelude::*;
use pyo3::types::{PyDict, PyModule, PyString, PyTuple};
use verin::{CallBudget, OperationId, OperationSignature, ParameterType, PendingClass, Value};

use crate::classes::Described;
use crate::conversion::{self, Argument, IntegerAs, Output};
use crate::{engine, expression::Expression, workspaces};

// The standard registry and the operation schemas are process-wide and
// immutable. Resolve the declared operation and its parameter types with
// one lookup on both eager and deferred binding paths.
#[derive(Clone, Copy)]
struct DeclaredOperation {
    id: OperationId,
    signature: &'static OperationSignature,
}

fn declaration(name: &str) -> Option<DeclaredOperation> {
    static DECLARATIONS: LazyLock<HashMap<&'static str, DeclaredOperation>> = LazyLock::new(|| {
        let registry = verin::registry();
        verin::declared_operations()
            .into_iter()
            .filter_map(|name| {
                let signature = verin::operation_signature(name)?;
                let id = registry.operation(name)?;
                Some((name, DeclaredOperation { id, signature }))
            })
            .collect()
    });
    DECLARATIONS.get(name).copied()
}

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

/// The unary expression form needs neither a varargs tuple nor generic
/// staging. The generator selects it only for receiver-only declarations.
#[pyfunction(signature = (name, receiver, /, *, budget=None))]
pub(crate) fn _defer_unary(
    py: Python<'_>,
    name: &str,
    receiver: &Bound<'_, PyAny>,
    budget: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyAny>> {
    let budget = conversion::call_budget(budget)?;
    if let Ok(receiver) = receiver.cast::<Expression>()
        && let Some(operation) = UnaryOperation::resolve(name)
    {
        return publish_unary(py, operation, receiver.get(), budget);
    }
    // An unbound method can still receive a convertible host value.
    let arguments = PyTuple::new(py, [receiver])?;
    invoke(py, name, &arguments, true, budget)
}

#[derive(Clone, Copy)]
struct UnaryOperation {
    id: OperationId,
    class: PendingClass,
}

impl UnaryOperation {
    fn resolve(name: &str) -> Option<Self> {
        if let Some(operation) = declaration(name) {
            return Some(Self {
                id: operation.id,
                class: operation.signature.pending_class,
            });
        }
        Some(Self {
            id: verin::registry().operation(name)?,
            class: PendingClass::Expression,
        })
    }
}

fn publish_unary(
    py: Python<'_>,
    operation: UnaryOperation,
    receiver: &Expression,
    budget: CallBudget,
) -> PyResult<Py<PyAny>> {
    let e = receiver.handle;
    let workspace = &receiver.workspace;
    let described = engine::run(py, workspace, move |ctx| {
        ctx.check_handle(e)?;
        let result = verin::defer_borrowed_operation(ctx, operation.id, &[Value::Expr(e)], budget)?;
        Described::of_publication(ctx, result, operation.id, operation.class)
    })?;
    described.wrap(py, workspace.clone())
}

// A receiver-only default-deferred method. Keep the class doc slot empty:
// callable instances expose the wrapped operation’s documentation.
#[pyclass(module = "verin._verin", name = "_UnaryDeferred", frozen)]
pub(crate) struct UnaryDeferred {
    function: Py<PyAny>,
    name: Box<str>,
    operation: OnceLock<UnaryOperation>,
}

#[pyfunction]
pub(crate) fn _unary_deferred(name: String, function: Py<PyAny>) -> UnaryDeferred {
    UnaryDeferred {
        function,
        name: name.into_boxed_str(),
        operation: OnceLock::new(),
    }
}

#[pymethods]
impl UnaryDeferred {
    fn __get__(
        slf: &Bound<'_, Self>,
        instance: &Bound<'_, PyAny>,
        _owner: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        if instance.is_none() {
            return Ok(slf.clone().into_any().unbind());
        }
        Py::new(
            slf.py(),
            BoundUnaryDeferred {
                descriptor: slf.clone().unbind(),
                receiver: instance.cast::<Expression>()?.clone().unbind(),
            },
        )
        .map(Py::into_any)
    }

    #[pyo3(signature = (*args, **kwargs))]
    fn __call__(
        &self,
        py: Python<'_>,
        args: &Bound<'_, PyTuple>,
        kwargs: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<Py<PyAny>> {
        self.function.bind(py).call(args, kwargs).map(Bound::unbind)
    }

    #[getter]
    fn lazy(&self, py: Python<'_>) -> Py<PyAny> {
        self.function.clone_ref(py)
    }

    #[getter]
    fn __wrapped__(&self, py: Python<'_>) -> Py<PyAny> {
        self.function.clone_ref(py)
    }

    #[getter]
    fn __doc__(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        self.function.bind(py).getattr("__doc__").map(Bound::unbind)
    }

    fn __getattr__(&self, py: Python<'_>, name: &Bound<'_, PyString>) -> PyResult<Py<PyAny>> {
        self.function.bind(py).getattr(name).map(Bound::unbind)
    }
}

// Binds an expression without running a Python forwarding frame.
#[pyclass(
    module = "verin._verin",
    name = "_BoundUnaryDeferred",
    frozen,
    freelist = 8
)]
pub(crate) struct BoundUnaryDeferred {
    descriptor: Py<UnaryDeferred>,
    receiver: Py<Expression>,
}

#[pymethods]
impl BoundUnaryDeferred {
    #[pyo3(signature = (*, budget=None))]
    fn __call__(&self, py: Python<'_>, budget: Option<&Bound<'_, PyAny>>) -> PyResult<Py<PyAny>> {
        let descriptor = self.descriptor.get();
        let operation = *descriptor.operation.get_or_init(|| {
            UnaryOperation::resolve(&descriptor.name)
                .expect("generated deferred operation is registered")
        });
        publish_unary(
            py,
            operation,
            self.receiver.get(),
            conversion::call_budget(budget)?,
        )
    }

    #[getter]
    fn lazy(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        self.__wrapped__(py)
    }

    #[getter]
    fn __wrapped__(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        self.descriptor
            .get()
            .function
            .bind(py)
            .call_method1("__get__", (self.receiver.bind(py),))
            .map(Bound::unbind)
    }

    #[getter]
    fn __doc__(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        self.descriptor.get().__doc__(py)
    }

    fn __getattr__(&self, py: Python<'_>, name: &Bound<'_, PyString>) -> PyResult<Py<PyAny>> {
        self.__wrapped__(py)?
            .bind(py)
            .getattr(name)
            .map(Bound::unbind)
    }
}

fn invoke(
    py: Python<'_>,
    name: &str,
    arguments: &Bound<'_, PyTuple>,
    defer: bool,
    budget: verin::CallBudget,
) -> PyResult<Py<PyAny>> {
    let declaration = declaration(name);
    let signature = declaration.map(|operation| operation.signature);
    let declared = signature.map_or(&[][..], |signature| signature.parameters);
    let count = arguments.len();
    let mut arguments = Arguments::build(
        count,
        arguments
            .iter()
            .enumerate()
            .map(|(index, argument)| convert_argument(py, declared.get(index), &argument)),
        || Argument::Ready(Value::Nothing),
    )?;
    let workspace = match arguments.as_slice().iter().find_map(Argument::workspace) {
        _ if name == "polynomial_ring" => workspaces::current(py)?,
        Some(workspace) => workspace.clone(),
        None => workspaces::current(py)?,
    };
    // Resolved before the engine call, so the name is not copied.
    let operation = declaration
        .map(|operation| operation.id)
        .or_else(|| verin::registry().operation(name));
    let unknown = operation.is_none().then(|| name.to_owned());
    let home = &workspace;
    let result = engine::run(py, home, |ctx| {
        arguments.with_values(
            |index, argument| {
                let integer = match declared.get(index) {
                    Some(kind) if argument.has_integer() && takes_integer_values(*kind) => {
                        IntegerAs::Value
                    }
                    _ => IntegerAs::Expression,
                };
                argument.into_value(ctx, home, integer)
            },
            |values| {
                let value = match operation {
                    Some(operation) if defer => verin::Value::Expr(
                        verin::defer_borrowed_operation(ctx, operation, values, budget)?,
                    ),
                    Some(operation) => {
                        match verin::run_declared_operation(ctx, operation, values, budget)? {
                            verin::CallOutcome::Value(value) => value,
                            verin::CallOutcome::Incomplete(part)
                                if signature.is_some_and(|signature| {
                                    signature.result == verin::CallResultKind::Truth
                                }) =>
                            {
                                verin::Value::Truth(verin::Truth::UnknownWith(part))
                            }
                            verin::CallOutcome::Incomplete(part) => verin::Value::Expr(part),
                        }
                    }
                    // Raises with "did you mean" suggestions.
                    None => ctx.call_named(&unknown.unwrap_or_default(), values)?,
                };
                Output::of(ctx, value)
            },
        )
    })?;
    result.into_python(py, &workspace)
}

fn convert_argument(
    py: Python<'_>,
    shape: Option<&ParameterType>,
    argument: &Bound<'_, PyAny>,
) -> PyResult<Argument> {
    match shape {
        Some(ParameterType::Budget | ParameterType::Optional(ParameterType::Budget)) => {
            conversion::budget(argument)
        }
        Some(ParameterType::Cost | ParameterType::Optional(ParameterType::Cost))
            if argument.is_callable() =>
        {
            Ok(Argument::CostFunction(argument.clone().unbind()))
        }
        Some(ParameterType::Optional(ParameterType::Mapping(
            ParameterType::Text,
            ParameterType::RewriteMethod,
        ))) => conversion::custom_methods(argument),
        Some(ParameterType::DecimalLiteral) => conversion::literal_argument(argument, false),
        Some(ParameterType::FloatInput) => conversion::literal_argument(argument, true),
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
            if argument.is_instance_of::<PyModule>()
                || argument.is_instance_of::<pyo3::types::PyString>()
            {
                return Err(pyo3::exceptions::PyTypeError::new_err(
                    "use a unit expression or a units system module, such as units.si, as the target",
                ));
            }
            conversion::argument(argument)
        }
        _ => conversion::argument(argument),
    }
}

/// Most binding calls have at most three arguments. Keep the Python-to-
/// engine staging buffers inline in that case. Deferred calls still take
/// ownership of their captured arguments as a vector.
enum Arguments<T> {
    Short { values: [T; 3], length: usize },
    Long(Vec<T>),
}

impl<T> Arguments<T> {
    fn as_slice(&self) -> &[T] {
        match self {
            Self::Short { values, length } => &values[..*length],
            Self::Long(values) => values,
        }
    }

    fn build<E>(
        length: usize,
        iter: impl Iterator<Item = Result<T, E>>,
        empty: impl Fn() -> T,
    ) -> Result<Self, E> {
        if length <= 3 {
            let mut values = std::array::from_fn(|_| empty());
            for (slot, item) in values.iter_mut().zip(iter) {
                *slot = item?;
            }
            Ok(Self::Short { values, length })
        } else {
            Ok(Self::Long(iter.collect::<Result<_, _>>()?))
        }
    }
}

impl Arguments<Argument> {
    // Keep the Python staging array on its original stack. Build the final
    // values directly at the point of use instead of moving both arrays
    // through the coroutine and generic iterator machinery.
    fn with_values<R>(
        &mut self,
        mut convert: impl FnMut(usize, Argument) -> Result<Value, verin::Error>,
        call: impl FnOnce(&[Value]) -> Result<R, verin::Error>,
    ) -> Result<R, verin::Error> {
        match self {
            Self::Short { values, length } => {
                let mut converted = [Value::Nothing, Value::Nothing, Value::Nothing];
                for (i, (argument, result)) in
                    values[..*length].iter_mut().zip(&mut converted).enumerate()
                {
                    *result = convert(
                        i,
                        std::mem::replace(argument, Argument::Ready(Value::Nothing)),
                    )?;
                }
                call(&converted[..*length])
            }
            Self::Long(values) => {
                let converted = std::mem::take(values)
                    .into_iter()
                    .enumerate()
                    .map(|(i, v)| convert(i, v))
                    .collect::<Result<Vec<_>, _>>()?;
                call(&converted)
            }
        }
    }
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
