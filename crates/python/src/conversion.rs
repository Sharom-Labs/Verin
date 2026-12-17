//! Python values to engine values and back, through one table.

use cedar::{Ctx, Error, Expr, Integer, Truth, Value};
use pyo3::IntoPyObjectExt;
use pyo3::exceptions::{PyNotImplementedError, PyTypeError};
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyInt, PyList, PyString, PyTuple};

use crate::expression::Expression;

/// An operand of an arithmetic fast path: an expression, or a Python `int`
/// that becomes an Integer inside the engine call.
pub(crate) enum Operand {
    Expression(Expr),
    Integer(Integer),
}

impl Operand {
    pub(crate) fn resolve(self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        match self {
            Operand::Expression(e) => Ok(e),
            Operand::Integer(value) => ctx.integer(value),
        }
    }
}

/// `None` when the object is not an operand, so the operator returns
/// `NotImplemented` and Python tries the other side.
pub(crate) fn operand(object: &Bound<'_, PyAny>) -> PyResult<Option<Operand>> {
    if let Ok(expression) = object.cast::<Expression>() {
        return Ok(Some(Operand::Expression(expression.get().handle)));
    }
    Ok(python_integer(object)?.map(Operand::Integer))
}

/// An exact integer from a Python `int` (but not a `bool`).
pub(crate) fn python_integer(object: &Bound<'_, PyAny>) -> PyResult<Option<Integer>> {
    if !object.is_instance_of::<PyInt>() || object.is_instance_of::<PyBool>() {
        return Ok(None);
    }
    if let Ok(small) = object.extract::<i64>() {
        return Ok(Some(Integer::from_i64(small)));
    }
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
    Ok(Some(Integer::from_sign_and_limbs(negative, limbs)))
}

/// An argument of the generic entry point, converted from Python without
/// the engine. Integers become expressions once inside the engine call.
pub(crate) enum Argument {
    Ready(Value),
    Integer(Integer),
    List(Vec<Argument>),
}

impl Argument {
    /// Every declared parameter that accepts a Python `int` today is an
    /// expression, so `int` becomes an Integer expression. An `Integer`
    /// parameter type will need the declared parameter types here.
    pub(crate) fn into_value(self, ctx: &Ctx<'_>) -> Result<Value, Error> {
        Ok(match self {
            Argument::Ready(value) => value,
            Argument::Integer(value) => Value::Expr(ctx.integer(value)?),
            Argument::List(items) => Value::List(
                items
                    .into_iter()
                    .map(|item| item.into_value(ctx))
                    .collect::<Result<_, _>>()?,
            ),
        })
    }
}

type Converter = fn(&Bound<'_, PyAny>) -> PyResult<Option<Argument>>;

/// Tried in order; the first that recognizes the object converts it. `bool`
/// comes before `int`, because `bool` is a subclass of `int` in Python.
const CONVERTERS: &[(&str, Converter)] = &[
    ("Expression", |o| {
        Ok(o.cast::<Expression>()
            .ok()
            .map(|e| Argument::Ready(Value::Expr(e.get().handle))))
    }),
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
    ("None", |o| {
        Ok(o.is_none().then_some(Argument::Ready(Value::Nothing)))
    }),
    ("list or tuple", |o| {
        if !(o.is_instance_of::<PyList>() || o.is_instance_of::<PyTuple>()) {
            return Ok(None);
        }
        let items = o
            .try_iter()?
            .map(|item| argument(&item?))
            .collect::<PyResult<_>>()?;
        Ok(Some(Argument::List(items)))
    }),
];

pub(crate) fn argument(object: &Bound<'_, PyAny>) -> PyResult<Argument> {
    for (_, converter) in CONVERTERS {
        if let Some(argument) = converter(object)? {
            return Ok(argument);
        }
    }
    let accepted: Vec<&str> = CONVERTERS.iter().map(|(name, _)| *name).collect();
    Err(PyTypeError::new_err(format!(
        "cannot pass a {} to Cedar; accepted: {}",
        object.get_type().name()?,
        accepted.join(", ")
    )))
}

/// An engine result as a Python value.
pub(crate) fn to_python(py: Python<'_>, value: Value) -> PyResult<Py<PyAny>> {
    match value {
        Value::Expr(e) => Expression::from(e).into_py_any(py),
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
        Value::List(items) => {
            let items = items
                .into_iter()
                .map(|item| to_python(py, item))
                .collect::<PyResult<Vec<_>>>()?;
            PyList::new(py, items)?.into_py_any(py)
        }
        Value::Nothing => Ok(py.None()),
        Value::Certificate(_) => Err(PyNotImplementedError::new_err(
            "certificates are not exposed to Python yet",
        )),
    }
}
