//! Construction fast paths: `Symbol`, `Integer`, and `Rational`.

use cedar::{Integer, SymbolOptions};
use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;

use crate::conversion::python_integer;
use crate::expression::Expression;
use crate::{decorations, engine};

/// `Symbol(name, decorations=None, domain=None)`: the symbol with this name
/// and decorations in the workspace, created if new. The domain defaults to
/// `Complexes`; redefining a name with another domain raises `NameConflict`.
#[pyfunction(name = "Symbol", signature = (name, decorations=None, domain=None))]
pub(crate) fn symbol(
    py: Python<'_>,
    name: &str,
    decorations: Option<&Bound<'_, PyAny>>,
    domain: Option<PyRef<'_, Expression>>,
) -> PyResult<Expression> {
    let options = SymbolOptions {
        decorations: match decorations {
            Some(object) if !object.is_none() => decorations::from_python(object)?,
            _ => Default::default(),
        },
        domain: domain.map(|domain| domain.handle),
    };
    engine::run(py, move |ctx| ctx.symbol(name, options)).map(Expression::from)
}

fn exact_integer(object: &Bound<'_, PyAny>, parameter: &str) -> PyResult<Integer> {
    python_integer(object)?.ok_or_else(|| {
        PyTypeError::new_err(format!(
            "{parameter} must be an int, not {}",
            object
                .get_type()
                .name()
                .map(|name| name.to_string())
                .unwrap_or_default()
        ))
    })
}

/// `Integer(value)`: an exact integer expression from a Python `int`.
#[pyfunction(name = "Integer")]
pub(crate) fn integer(py: Python<'_>, value: &Bound<'_, PyAny>) -> PyResult<Expression> {
    let value = exact_integer(value, "value")?;
    engine::run(py, move |ctx| ctx.integer(value)).map(Expression::from)
}

/// `Rational(numerator, denominator)`: an exact rational, in lowest terms.
/// A zero denominator raises `Undefined`.
#[pyfunction(name = "Rational")]
pub(crate) fn rational(
    py: Python<'_>,
    numerator: &Bound<'_, PyAny>,
    denominator: &Bound<'_, PyAny>,
) -> PyResult<Expression> {
    let numerator = exact_integer(numerator, "numerator")?;
    let denominator = exact_integer(denominator, "denominator")?;
    engine::run(py, move |ctx| {
        let numerator = ctx.integer(numerator)?;
        let denominator = ctx.integer(denominator)?;
        let reciprocal = ctx.power(denominator, ctx.integer(Integer::from_i64(-1))?)?;
        ctx.multiply(numerator, reciprocal)
    })
    .map(Expression::from)
}
