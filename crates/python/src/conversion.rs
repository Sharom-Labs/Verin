//! Python values to engine values and back, through one table.

use std::sync::Arc;

use pyo3::IntoPyObjectExt;
use pyo3::exceptions::{PyNotImplementedError, PyTypeError};
use pyo3::prelude::*;
use pyo3::sync::PyOnceLock;
use pyo3::types::{
    PyBool, PyBytes, PyDelta, PyDeltaAccess, PyDict, PyFloat, PyFrozenSet, PyInt, PyList, PySet,
    PyString, PyTuple, PyType,
};
use verin::{Ctx, Error, Expr, Integer, Rational, Truth, Value};

use crate::callbacks;
use crate::classes::Described;
use crate::expression::Expression;
use crate::workspaces;
use crate::workspaces::Workspace;

/// An expression from Python: its handle, and its workspace when that is
/// not the workspace of the call (it is then copied in, if it can be).
pub(crate) struct Handle {
    handle: Expr,
    foreign: Option<Arc<Workspace>>,
}

impl Handle {
    /// `expression` as an operand of a call running in `home`.
    pub(crate) fn of(expression: &Expression, home: &Arc<Workspace>) -> Handle {
        Handle {
            handle: expression.handle,
            foreign: (!Arc::ptr_eq(&expression.workspace, home))
                .then(|| expression.workspace.clone()),
        }
    }

    pub(crate) fn resolve(self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        match self.foreign {
            None => {
                ctx.check_handle(self.handle)?;
                Ok(self.handle)
            }
            Some(source) => workspaces::import(ctx, &source, self.handle),
        }
    }
}

/// An operand of an arithmetic fast path: an expression, or a Python `int`
/// that becomes an Integer inside the engine call.
pub(crate) enum Operand {
    Expression(Handle),
    Integer(Integer),
}

impl Operand {
    #[inline]
    pub(crate) fn resolve(self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        match self {
            Operand::Expression(handle) => handle.resolve(ctx),
            Operand::Integer(value) => ctx.integer(value),
        }
    }

    /// Arithmetic validates both local handles when it reads their facts.
    #[inline]
    pub(crate) fn resolve_for_arithmetic(self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        match self {
            Operand::Expression(Handle {
                handle,
                foreign: None,
            }) => Ok(handle),
            other => other.resolve(ctx),
        }
    }
}

/// `None` when the object is not an operand, so the operator returns
/// `NotImplemented` and Python tries the other side.
#[inline]
pub(crate) fn operand(
    object: &Bound<'_, PyAny>,
    home: &Arc<Workspace>,
) -> PyResult<Option<Operand>> {
    if let Ok(integer) = object.cast_exact::<PyInt>() {
        return exact_python_integer(integer.as_any()).map(|value| Some(Operand::Integer(value)));
    }
    if let Ok(expression) = object.cast::<Expression>() {
        return Ok(Some(Operand::Expression(Handle::of(
            expression.get(),
            home,
        ))));
    }
    integer_operand(object)
}

#[inline(never)]
fn integer_operand(object: &Bound<'_, PyAny>) -> PyResult<Option<Operand>> {
    if let Some(value) = python_integer(object)? {
        return Ok(Some(Operand::Integer(value)));
    }
    refuse_host_float(object)?;
    Ok(None)
}

/// NumPy float scalars have `numpy.floating` in their type hierarchy.
/// Inspect the hierarchy without importing NumPy or widening long doubles.
fn numpy_float(object: &Bound<'_, PyAny>) -> PyResult<bool> {
    for base in object.get_type().mro().iter() {
        let base = base.cast::<pyo3::types::PyType>()?;
        if base.name()?.to_str()? == "floating" && base.module()?.to_str()? == "numpy" {
            return Ok(true);
        }
    }
    Ok(false)
}

fn refuse_host_float(object: &Bound<'_, PyAny>) -> PyResult<()> {
    if object.is_instance_of::<PyFloat>() || numpy_float(object)? {
        return Err(PyTypeError::new_err(
            "host floats are not implicit Verin values; use Float(value, read_as=\"printed\") or exact(\"0.1\"); choose read_as=\"stored\" to preserve the binary value",
        ));
    }
    Ok(())
}

/// Normalize a built-in Python float before repr/ratio so float subclasses
/// cannot replace Python's decimal reading. NumPy supplies its own
/// shortest decimal and exact stored ratio, without converting to double.
pub(crate) fn literal_argument(
    object: &Bound<'_, PyAny>,
    include_stored: bool,
) -> PyResult<Argument> {
    let py = object.py();
    let (source, printed) = if numpy_float(object)? {
        (object.clone(), object.str()?.to_str()?.to_owned())
    } else if let Ok(float) = object.cast::<PyFloat>() {
        let source = PyFloat::new(py, float.value());
        let printed = source.repr()?.to_str()?.to_owned();
        (source.into_any(), printed)
    } else {
        return argument(object);
    };
    if matches!(printed.as_str(), "nan" | "inf" | "-inf" | "+inf") || !include_stored {
        // The engine rejects nonfinite decimal readings for both operations.
        return Ok(Argument::Ready(Value::Text(printed)));
    }
    let pair = source.call_method0("as_integer_ratio")?;
    let (numerator, denominator) = pair.extract::<(Bound<'_, PyAny>, Bound<'_, PyAny>)>()?;
    let integer = |part: &Bound<'_, PyAny>| {
        python_integer(part)?.ok_or_else(|| {
            PyTypeError::new_err("expected an exact integer in the stored float ratio")
        })
    };
    Ok(Argument::Ready(Value::List(vec![
        Value::Text(printed),
        Value::Integer(integer(&numerator)?),
        Value::Integer(integer(&denominator)?),
    ])))
}

pub(crate) fn host_integer<'py>(py: Python<'py>, value: &Integer) -> PyResult<Bound<'py, PyAny>> {
    if let Some(small) = value.to_i64() {
        return Ok(small.into_pyobject(py)?.into_any());
    }
    let bytes: Vec<_> = value
        .magnitude_limbs()
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    let magnitude = py
        .get_type::<PyInt>()
        .call_method1("from_bytes", (PyBytes::new(py, &bytes), "little"))?;
    if value.is_negative() {
        magnitude.neg()
    } else {
        Ok(magnitude)
    }
}

/// An exact integer from a Python `int` (but not a `bool`).
pub(crate) fn python_integer(object: &Bound<'_, PyAny>) -> PyResult<Option<Integer>> {
    if !object.is_instance_of::<PyInt>() || object.is_instance_of::<PyBool>() {
        return Ok(None);
    }
    exact_python_integer(object).map(Some)
}

#[inline]
fn exact_python_integer(object: &Bound<'_, PyAny>) -> PyResult<Integer> {
    if let Ok(small) = object.extract::<i64>() {
        return Ok(Integer::from_i64(small));
    }
    large_python_integer(object)
}

#[cold]
fn large_python_integer(object: &Bound<'_, PyAny>) -> PyResult<Integer> {
    // Larger ints go through their bytes: linear time, no decimal parse.
    let negative = object.lt(0)?;
    let magnitude = object.call_method0("__abs__")?;
    let bits: u64 = magnitude.call_method0("bit_length")?.extract()?;
    let length = bits.div_ceil(8);
    let bytes = magnitude.call_method1("to_bytes", (length, "little"))?;
    let bytes: &[u8] = bytes.extract()?;
    let mut limbs = Vec::with_capacity(bytes.len().div_ceil(8));
    for chunk in bytes.chunks(8) {
        let mut word = [0u8; 8];
        word[..chunk.len()].copy_from_slice(chunk);
        limbs.push(u64::from_le_bytes(word));
    }
    Ok(Integer::from_sign_and_limbs(negative, limbs))
}

/// A callback returned something its parameter cannot use.
fn invalid_result(parameter: &str, message: &str) -> Error {
    Error::new(
        verin::ErrorKind::InvalidArgument {
            parameter: parameter.to_owned(),
        },
        message,
    )
}

/// What a declared parameter makes of a Python `int`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IntegerAs {
    /// An Integer expression (expression and condition parameters).
    Expression,
    /// An exact integer value (`Integer` parameters).
    Value,
}

/// An argument of the generic entry point, converted from Python without
/// the engine. Integers and expressions are settled inside the engine call.
pub(crate) enum Argument {
    Ready(Value),
    Expression(Expr, Arc<Workspace>),
    Integer(Integer),
    Fraction(Integer, Integer),
    List(Vec<Argument>),
    CostFunction(Py<PyAny>),
    Function(&'static str),
    RewriteFunction(Py<PyAny>),
}

impl Argument {
    /// The workspace of the first expression in the argument, if any.
    pub(crate) fn workspace(&self) -> Option<&Arc<Workspace>> {
        match self {
            Argument::Expression(_, workspace) => Some(workspace),
            Argument::List(items) => items.iter().find_map(Argument::workspace),
            _ => None,
        }
    }

    /// Whether the argument has a Python `int` anywhere in it.
    pub(crate) fn has_integer(&self) -> bool {
        match self {
            Argument::Integer(_) => true,
            Argument::List(items) => items.iter().any(Argument::has_integer),
            _ => false,
        }
    }

    /// Resolves the argument in `ctx`, whose workspace is `home`. A Python
    /// `int` becomes what the declared parameter expects.
    pub(crate) fn into_value(
        self,
        ctx: &Ctx<'_>,
        home: &Arc<Workspace>,
        integer: IntegerAs,
    ) -> Result<Value, Error> {
        Ok(match self {
            Argument::Ready(value) => value,
            Argument::Function(name) => {
                let function = ctx.registry().function(name).ok_or_else(|| {
                    Error::new(
                        verin::ErrorKind::Internal,
                        format!("missing function '{name}'"),
                    )
                })?;
                Value::Expr(ctx.function_value(function)?)
            }
            Argument::CostFunction(callable) => {
                verin::Cost::measure(callbacks::function(callable, home, |_, output| {
                    let cost = python_integer(output)?
                        .and_then(|n| n.to_i128())
                        .and_then(|n| u64::try_from(n).ok());
                    Ok(cost.ok_or_else(|| {
                        invalid_result(
                            "cost",
                            "cost must return a nonnegative integer fitting in 64 bits",
                        )
                    }))
                }))
                .into_value()
            }
            Argument::RewriteFunction(callable) => {
                let workspace = home.clone();
                verin::CustomMethod::callable(callbacks::function(
                    callable,
                    home,
                    move |ctx, output| {
                        if output.is_none() {
                            return Ok(Ok(None));
                        }
                        let Ok(expression) = output.cast::<Expression>() else {
                            return Ok(Err(invalid_result(
                                "method_custom",
                                "a custom method must return an expression or None",
                            )));
                        };
                        Ok(Handle::of(expression.get(), &workspace)
                            .resolve(ctx)
                            .map(Some))
                    },
                ))
                .into_value()
            }
            Argument::Expression(e, workspace) => {
                let handle = Handle {
                    handle: e,
                    foreign: (!Arc::ptr_eq(&workspace, home)).then_some(workspace),
                };
                Value::Expr(handle.resolve(ctx)?)
            }
            Argument::Integer(value) => match integer {
                IntegerAs::Expression => Value::Expr(ctx.integer(value)?),
                IntegerAs::Value => Value::Integer(value),
            },
            Argument::Fraction(numerator, denominator) => Value::Expr(ctx.rational(
                Rational::new(numerator, denominator, ctx.run()).map_err(Error::from)?,
            )?),
            Argument::List(items) => Value::List(
                items
                    .into_iter()
                    .map(|item| item.into_value(ctx, home, integer))
                    .collect::<Result<_, _>>()?,
            ),
        })
    }
}

type Converter = fn(&Bound<'_, PyAny>) -> PyResult<Option<Argument>>;

/// Tried in order; the first that recognizes the object converts it. `bool`
/// comes before `int`, because `bool` is a subclass of `int` in Python.
const CONVERTERS: &[(&str, Converter)] = &[
    ("bool", |o| {
        Ok(o.cast::<PyBool>()
            .ok()
            .map(|b| Argument::Ready(Value::Bool(b.is_true()))))
    }),
    ("int", |o| Ok(python_integer(o)?.map(Argument::Integer))),
    ("str", |o| {
        Ok(match o.cast::<PyString>() {
            Ok(text) => Some(Argument::Ready(Value::Text(text.to_str()?.to_owned()))),
            Err(_) => None,
        })
    }),
];

/// The host spellings of a schema budget. Keep `timedelta` exact to
/// microseconds, including durations too long for `total_seconds` to round
/// trip. The engine validates the range and applies the stop rule.
pub(crate) fn budget(object: &Bound<'_, PyAny>) -> PyResult<Argument> {
    fn duration(object: &Bound<'_, PyAny>) -> PyResult<Value> {
        Ok(Value::List(vec![
            Value::Text("duration_nanoseconds".to_owned()),
            Value::Integer(duration_nanos(object)?),
        ]))
    }
    let value = if object.is_none() {
        Value::Nothing
    } else if let Ok(dict) = object.cast::<PyDict>() {
        let mut pairs = Vec::with_capacity(dict.len());
        for (key, value) in dict.iter() {
            let key = key.cast::<PyString>()?.to_str()?;
            let limit = match key {
                "memory" => Value::Integer(python_integer(&value)?.ok_or_else(|| {
                    PyTypeError::new_err("the memory budget must be an integer number of bytes")
                })?),
                "time" => duration(&value)?,
                _ => Value::Nothing, // the engine rejects unknown keys
            };
            pairs.push(Value::List(vec![Value::Text(key.to_owned()), limit]));
        }
        Value::List(pairs)
    } else {
        duration(object)?
    };
    Ok(Argument::Ready(value))
}

/// A named mapping of callables or ordered iterables of symbolic rules.
pub(crate) fn custom_methods(object: &Bound<'_, PyAny>) -> PyResult<Argument> {
    if object.is_none() {
        return Ok(Argument::Ready(Value::Nothing));
    }
    let methods = object.cast::<PyDict>().map_err(|_| {
        PyTypeError::new_err(
            "method_custom takes a dict of names to ordered rule sets or callables",
        )
    })?;
    let mut pairs = Vec::with_capacity(methods.len());
    for (name, method) in methods.iter() {
        let name = name.cast::<PyString>()?.to_str()?.to_owned();
        let method = if method.is_callable() {
            Argument::RewriteFunction(method.unbind())
        } else {
            if method.is_instance_of::<PySet>()
                || method.is_instance_of::<PyFrozenSet>()
                || method.is_instance_of::<PyString>()
                || method.is_instance_of::<PyDict>()
            {
                return Err(PyTypeError::new_err(
                    "a custom rule set must be an ordered iterable of rules",
                ));
            }
            Argument::List(
                method
                    .try_iter()?
                    .map(|rule| {
                        let rule = rule?;
                        let rule = rule.cast::<Expression>().map_err(|_| {
                            PyTypeError::new_err("create each custom rule with verin.Rule")
                        })?;
                        let rule = rule.get();
                        Ok(Argument::Expression(rule.handle, rule.workspace.clone()))
                    })
                    .collect::<PyResult<_>>()?,
            )
        };
        pairs.push(Argument::List(vec![
            Argument::Ready(Value::Text(name)),
            method,
        ]));
    }
    Ok(Argument::List(pairs))
}

fn duration_nanos(object: &Bound<'_, PyAny>) -> PyResult<Integer> {
    let delta = object
        .cast::<PyDelta>()
        .map_err(|_| PyTypeError::new_err("the time budget must be a datetime.timedelta"))?;
    let seconds = i128::from(delta.get_days()) * 86_400 + i128::from(delta.get_seconds());
    Ok(Integer::from_i128(
        seconds * 1_000_000_000 + i128::from(delta.get_microseconds()) * 1_000,
    ))
}

pub(crate) fn call_budget(object: Option<&Bound<'_, PyAny>>) -> PyResult<verin::CallBudget> {
    fn limit(key: &str, value: Integer) -> Value {
        Value::List(vec![Value::Text(key.to_owned()), Value::Integer(value)])
    }
    let Some(object) = object.filter(|object| !object.is_none()) else {
        return Ok(verin::CallBudget::default());
    };
    let values = if let Ok(mapping) = object.cast::<PyDict>() {
        let mut limits = Vec::with_capacity(mapping.len());
        for (key, value) in mapping.iter() {
            let key = key.cast::<PyString>()?.to_str()?;
            let value = match key {
                "time" => duration_nanos(&value)?,
                "memory" => python_integer(&value)?.ok_or_else(|| {
                    PyTypeError::new_err("the memory budget must be an integer in bytes")
                })?,
                _ => {
                    return Err(crate::errors::to_python(
                        object.py(),
                        Error::new(
                            verin::ErrorKind::InvalidArgument {
                                parameter: "budget".into(),
                            },
                            "budget keys are time and memory",
                        ),
                    ));
                }
            };
            limits.push(limit(key, value));
        }
        limits
    } else {
        vec![limit("time", duration_nanos(object)?)]
    };
    verin::CallBudget::from_value(&Value::List(values))
        .map_err(|error| crate::errors::to_python(object.py(), error))
}

static FRACTION_TYPE: PyOnceLock<Py<PyType>> = PyOnceLock::new();

pub(crate) fn fraction_type(py: Python<'_>) -> PyResult<&Bound<'_, PyType>> {
    let kind = FRACTION_TYPE.get_or_try_init(py, || {
        Ok::<_, PyErr>(
            py.import("fractions")?
                .getattr("Fraction")?
                .cast_into::<PyType>()?
                .unbind(),
        )
    })?;
    Ok(kind.bind(py))
}

pub(crate) fn fraction(object: &Bound<'_, PyAny>) -> PyResult<Option<Argument>> {
    if !object.is_instance(fraction_type(object.py())?)? {
        return Ok(None);
    }
    let component = |name| {
        python_integer(&object.getattr(name)?)?.ok_or_else(|| {
            PyTypeError::new_err("a Fraction's numerator and denominator must be exact integers")
        })
    };
    Ok(Some(Argument::Fraction(
        component("numerator")?,
        component("denominator")?,
    )))
}

/// A host container is not an expression: conversion runs on Python's
/// stack, and the object may even contain itself. Finish children before
/// their parent without recursive calls into the converter.
pub(crate) enum Container {
    List,
    Tuple,
    Dict,
}

pub(crate) fn containers<T>(
    root: &Bound<'_, PyAny>,
    pair_lists: bool,
    leaf: impl Fn(&Bound<'_, PyAny>) -> PyResult<T>,
    finish: impl Fn(Container, Vec<T>) -> T,
) -> PyResult<T> {
    enum Job<'py> {
        Visit(Bound<'py, PyAny>, usize),
        Finish(Container, usize),
    }
    let mut todo = vec![Job::Visit(root.clone(), 0)];
    let mut values = Vec::new();
    while let Some(job) = todo.pop() {
        match job {
            Job::Finish(kind, start) => {
                let children = values.split_off(start);
                values.push(finish(kind, children));
            }
            Job::Visit(item, depth) => {
                let kind = if item.is_instance_of::<PyList>() {
                    Container::List
                } else if item.is_instance_of::<PyTuple>() {
                    Container::Tuple
                } else if item.is_instance_of::<PyDict>() {
                    Container::Dict
                } else {
                    values.push(leaf(&item)?);
                    continue;
                };
                let depth = depth
                    + if pair_lists && matches!(kind, Container::Dict) {
                        2
                    } else {
                        1
                    };
                if depth > verin::MAX_CONTAINER_DEPTH {
                    return Err(PyTypeError::new_err(format!(
                        "containers nest too deeply (maximum nesting {}); check for cycles",
                        verin::MAX_CONTAINER_DEPTH
                    )));
                }
                todo.push(Job::Finish(kind, values.len()));
                let first = todo.len();
                if let Ok(dict) = item.cast::<PyDict>() {
                    for (key, value) in dict.iter() {
                        todo.push(Job::Visit(key, depth));
                        todo.push(Job::Visit(value, depth));
                    }
                } else {
                    for child in item.try_iter()? {
                        todo.push(Job::Visit(child?, depth));
                    }
                }
                todo[first..].reverse();
            }
        }
    }
    Ok(values.pop().expect("converted root"))
}

pub(crate) fn pairs<T>(items: Vec<T>) -> impl Iterator<Item = (T, T)> {
    let mut iter = items.into_iter();
    std::iter::from_fn(move || Some((iter.next()?, iter.next().expect("dictionary value"))))
}

#[inline]
pub(crate) fn argument(object: &Bound<'_, PyAny>) -> PyResult<Argument> {
    if let Some(argument) = immediate_argument(object) {
        return Ok(argument);
    }
    container_or_scalar_argument(object)
}

// Expression operands and omitted options are the usual binding inputs.
// Check them before dispatching to the container/foreign-value converter.
#[inline]
fn immediate_argument(object: &Bound<'_, PyAny>) -> Option<Argument> {
    if object.is_none() {
        return Some(Argument::Ready(Value::Nothing));
    }
    object.cast::<Expression>().ok().map(|e| {
        let e = e.get();
        Argument::Expression(e.handle, e.workspace.clone())
    })
}

#[inline(never)]
fn container_or_scalar_argument(object: &Bound<'_, PyAny>) -> PyResult<Argument> {
    if object.is_instance_of::<PyList>()
        || object.is_instance_of::<PyTuple>()
        || object.is_instance_of::<PyDict>()
    {
        return containers(object, true, argument_leaf, |kind, items| match kind {
            Container::Dict => Argument::List(
                pairs(items)
                    .map(|(k, v)| Argument::List(vec![k, v]))
                    .collect(),
            ),
            _ => Argument::List(items),
        });
    }
    scalar_argument(object)
}

fn argument_leaf(object: &Bound<'_, PyAny>) -> PyResult<Argument> {
    match immediate_argument(object) {
        Some(argument) => Ok(argument),
        None => scalar_argument(object),
    }
}

fn scalar_argument(object: &Bound<'_, PyAny>) -> PyResult<Argument> {
    for (_, converter) in CONVERTERS {
        if let Some(argument) = converter(object)? {
            return Ok(argument);
        }
    }
    refuse_host_float(object)?;
    if let Some(argument) = fraction(object)? {
        return Ok(argument);
    }
    let accepted: Vec<&str> = std::iter::once("Expression")
        .chain(CONVERTERS.iter().map(|(name, _)| *name))
        .chain(["list or tuple", "dict", "None", "Fraction"])
        .collect();
    Err(PyTypeError::new_err(format!(
        "cannot pass a {} to Verin; accepted: {}",
        object.get_type().name()?,
        accepted.join(", ")
    )))
}

/// An engine result with each expression's class decided, ready to become
/// a Python value once the GIL is held again.
pub(crate) enum Output {
    Expression(Described),
    List(Vec<Output>),
    Tuple(Vec<Output>),
    Mapping(Vec<(Output, Output)>),
    Other(Value),
    Certificate(Box<Output>),
}

impl Output {
    pub(crate) fn of(ctx: &Ctx<'_>, value: Value) -> Result<Output, Error> {
        Ok(match value {
            Value::Expr(e) => Output::Expression(Described::of(ctx, e)?),
            Value::Truth(Truth::UnknownWith(e)) => Output::Expression(Described::undecided(e)),
            Value::List(items) => Output::List(
                items
                    .into_iter()
                    .map(|item| Output::of(ctx, item))
                    .collect::<Result<_, _>>()?,
            ),
            value @ Value::Certificate(_) => Output::Certificate(Box::new(Output::of(
                ctx,
                verin_session::certificate(ctx, &value)?,
            )?)),
            other => Output::Other(other),
        })
    }

    /// The Python value; expressions belong to `workspace`.
    pub(crate) fn into_python(
        self,
        py: Python<'_>,
        workspace: &Arc<Workspace>,
    ) -> PyResult<Py<PyAny>> {
        match self {
            Output::Expression(described) => described.wrap(py, workspace.clone()),
            tree @ (Output::List(_) | Output::Tuple(_) | Output::Mapping(_)) => {
                enum Job {
                    Visit(Output),
                    Finish(Container, usize),
                }
                let mut todo = vec![Job::Visit(tree)];
                let mut values = Vec::new();
                while let Some(job) = todo.pop() {
                    match job {
                        Job::Visit(item) => match item {
                            Output::List(items) => {
                                todo.push(Job::Finish(Container::List, values.len()));
                                todo.extend(items.into_iter().rev().map(Job::Visit));
                            }
                            Output::Tuple(items) => {
                                todo.push(Job::Finish(Container::Tuple, values.len()));
                                todo.extend(items.into_iter().rev().map(Job::Visit));
                            }
                            Output::Mapping(items) => {
                                todo.push(Job::Finish(Container::Dict, values.len()));
                                for (k, v) in items.into_iter().rev() {
                                    todo.push(Job::Visit(v));
                                    todo.push(Job::Visit(k));
                                }
                            }
                            leaf => values.push(leaf.into_python(py, workspace)?),
                        },
                        Job::Finish(kind, start) => {
                            let items = values.split_off(start);
                            values.push(match kind {
                                Container::List => PyList::new(py, items)?.into_py_any(py)?,
                                Container::Tuple => PyTuple::new(py, items)?.into_py_any(py)?,
                                Container::Dict => {
                                    let mapping = PyDict::new(py);
                                    for (k, v) in pairs(items) {
                                        mapping.set_item(k, v)?;
                                    }
                                    mapping.into_py_any(py)?
                                }
                            });
                        }
                    }
                }
                Ok(values.pop().expect("converted root"))
            }
            Output::Other(value) => plain(py, value),
            Output::Certificate(fields) => py
                .import("verin._reports")?
                .getattr("_recorded_certificate")?
                .call1((fields.into_python(py, workspace)?,))
                .map(Bound::unbind),
        }
    }
}

/// A result that is not an expression.
fn plain(py: Python<'_>, value: Value) -> PyResult<Py<PyAny>> {
    match value {
        Value::Bool(b) => b.into_py_any(py),
        Value::Truth(Truth::True) => true.into_py_any(py),
        Value::Truth(Truth::False) => false.into_py_any(py),
        Value::Truth(Truth::Unknown) => Ok(py.None()),
        Value::Integer(value) => match value.to_i64() {
            Some(small) => small.into_py_any(py),
            None => py
                .get_type::<PyInt>()
                .call1((value.to_decimal(),))
                .map(Bound::unbind),
        },
        Value::Text(text) => text.into_py_any(py),
        Value::Nothing => Ok(py.None()),
        Value::Certificate(_) => Err(PyNotImplementedError::new_err(
            "certificates are not exposed to Python yet",
        )),
        Value::CostFunction(_) => Err(PyNotImplementedError::new_err(
            "an in-process callback cannot be returned to Python",
        )),
        Value::Expr(_) | Value::List(_) | Value::Truth(Truth::UnknownWith(_)) => {
            Err(PyNotImplementedError::new_err(
                "an expression result was not classified; a bug in the binding",
            ))
        }
    }
}
