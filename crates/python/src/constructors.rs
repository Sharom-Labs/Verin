//! Construction fast paths: `Symbol(...)` and `Integer(...)` (native
//! constructors), `Rational(...)` (which can give an `Integer`, so its
//! `__new__` is set from Python), and `_verin.construct` for registered
//! functions by exact name (the standard sets, `Interval`, `Condition.true`).

use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use pyo3::types::PyTuple;
use pyo3::{IntoPyObjectExt, PyClassInitializer};
use verin::{Error, ErrorKind, Integer as ExactInteger, Rational as ExactRational, SymbolOptions};

use crate::classes::{Integer, Number, Symbol};
use crate::conversion::{Handle, Operand, operand, python_integer};
use crate::expression::Expression;
use crate::{decorations, engine, workspaces};

#[pymethods]
impl Symbol {
    /// `Symbol(name, decorations=None, domain=None, quantity=None)`: the
    /// symbol with this name and decorations in the current workspace,
    /// created if new. The domain defaults to `Complexes`; redefining a name
    /// with another domain raises `NameConflict`. `quantity=` takes a kind
    /// (`units.mass`): the symbol's domain is then the set of quantities of
    /// that kind, with `domain=` narrowing their values.
    #[new]
    #[pyo3(signature = (name, decorations=None, domain=None, quantity=None))]
    fn new(
        py: Python<'_>,
        name: &str,
        decorations: Option<&Bound<'_, PyAny>>,
        domain: Option<PyRef<'_, Expression>>,
        quantity: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<PyClassInitializer<Symbol>> {
        let workspace = workspaces::current(py)?;
        let decorations = match decorations {
            Some(object) if !object.is_none() => decorations::from_python(object)?,
            _ => Default::default(),
        };
        let domain = domain.map(|domain| Handle::of(&domain, &workspace));
        let quantity = match quantity {
            Some(object) if !object.is_none() => {
                let kind = kind_set(object)?;
                Some(Handle::of(&kind, &workspace))
            }
            _ => None,
        };
        let handle = engine::run(py, &workspace, move |ctx| {
            let domain = domain.map(|domain| domain.resolve(ctx)).transpose()?;
            let domain = match quantity {
                Some(kind) => Some(quantity_domain(ctx, kind.resolve(ctx)?, domain)?),
                None => domain,
            };
            let options = SymbolOptions {
                decorations,
                domain,
            };
            ctx.symbol(name, options)
        })?;
        Ok(PyClassInitializer::from(Expression::new(handle, workspace)).add_subclass(Symbol {}))
    }
}

/// A quantity kind: its set of quantities (a kind object's `set`, or the
/// set itself).
fn kind_set<'py>(object: &Bound<'py, PyAny>) -> PyResult<PyRef<'py, Expression>> {
    if let Ok(set) = object.cast::<Expression>() {
        return Ok(set.borrow());
    }
    match object.getattr("set") {
        Ok(set) => Ok(set.cast::<Expression>()?.borrow()),
        Err(_) => Err(PyTypeError::new_err(
            "quantity= takes a quantity kind, such as units.mass",
        )),
    }
}

/// The domain of a `quantity=` symbol: the kind's set, with its values
/// narrowed to `domain` when one is given (`Quantities(kind, domain)`).
fn quantity_domain(
    ctx: &verin::Ctx<'_>,
    kind: verin::Expr,
    domain: Option<verin::Expr>,
) -> Result<verin::Expr, Error> {
    let Some(domain) = domain else {
        return Ok(kind);
    };
    let quantities = ctx
        .registry()
        .function("Quantities")
        .ok_or_else(|| Error::new(ErrorKind::Internal, "units are not registered"))?;
    ctx.construct(quantities, &[kind, domain])
}

fn exact_integer(object: &Bound<'_, PyAny>, parameter: &str) -> PyResult<ExactInteger> {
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

#[pymethods]
impl Integer {
    /// `Integer(value)`: an exact integer from a Python `int`.
    #[new]
    fn new(py: Python<'_>, value: &Bound<'_, PyAny>) -> PyResult<PyClassInitializer<Integer>> {
        let value = exact_integer(value, "value")?;
        let workspace = workspaces::current(py)?;
        let handle = engine::run(py, &workspace, move |ctx| ctx.integer(value))?;
        Ok(PyClassInitializer::from(Expression::new(handle, workspace))
            .add_subclass(Number {})
            .add_subclass(Integer {}))
    }
}

/// `Rational(numerator, denominator)`: an exact rational in lowest terms,
/// an `Integer` when the denominator divides the numerator. A zero
/// denominator raises `Undefined`. Reducing huge values can take a while;
/// time or memory exhaustion leaves the call unevaluated, and Ctrl-C raises.
#[pyfunction(signature=(numerator, denominator, *, budget=None))]
pub(crate) fn rational(
    py: Python<'_>,
    numerator: &Bound<'_, PyAny>,
    denominator: &Bound<'_, PyAny>,
    budget: Option<&Bound<'_, PyAny>>,
) -> PyResult<Py<PyAny>> {
    let numerator = exact_integer(numerator, "numerator")?;
    let denominator = exact_integer(denominator, "denominator")?;
    let budget = crate::conversion::call_budget(budget)?;
    let workspace = workspaces::current(py)?;
    engine::run_expression(py, &workspace, move |ctx| {
        let arguments = [
            verin::Value::Integer(numerator),
            verin::Value::Integer(denominator),
        ];
        match verin::run_intrinsic(ctx, "rational", &arguments, budget, |ctx| {
            let [
                verin::Value::Integer(numerator),
                verin::Value::Integer(denominator),
            ] = &arguments
            else {
                unreachable!("rational arguments are exact integers");
            };
            if denominator.is_zero() {
                // Construction raises `Undefined` with the failed condition.
                let numerator = ctx.integer(numerator.clone())?;
                let denominator = ctx.integer(denominator.clone())?;
                let reciprocal =
                    ctx.power(denominator, ctx.integer(ExactInteger::from_i64(-1))?)?;
                return ctx.multiply(numerator, reciprocal).map(verin::Value::Expr);
            }
            let value = ExactRational::new(numerator.clone(), denominator.clone(), ctx.run())?;
            ctx.rational(value).map(verin::Value::Expr)
        })? {
            verin::CallOutcome::Value(verin::Value::Expr(expression))
            | verin::CallOutcome::Incomplete(expression) => Ok(expression),
            _ => unreachable!("rational returns a mathematical expression"),
        }
    })
}

/// `_verin.construct(name, *arguments)`: the registered function `name`
/// applied to expressions or Python ints, through construction. Private:
/// the public names (`Reals`, `Interval`, ...) are built on it in Python.
#[pyfunction(signature = (name, *arguments))]
pub(crate) fn construct(
    py: Python<'_>,
    name: &str,
    arguments: &Bound<'_, PyTuple>,
) -> PyResult<Py<PyAny>> {
    let workspace = match arguments.iter().find_map(|argument| {
        argument
            .cast::<Expression>()
            .ok()
            .map(|e| e.get().workspace.clone())
    }) {
        Some(workspace) => workspace,
        None => workspaces::current(py)?,
    };
    let operands = arguments
        .iter()
        .map(|argument| {
            operand(&argument, &workspace)?.ok_or_else(|| {
                PyTypeError::new_err(format!(
                    "{name} takes expressions and ints, not {}",
                    argument
                        .get_type()
                        .name()
                        .map(|name| name.to_string())
                        .unwrap_or_default()
                ))
            })
        })
        .collect::<PyResult<Vec<Operand>>>()?;
    let function = verin::registry().function(name).ok_or_else(|| {
        crate::errors::to_python(
            py,
            Error::new(
                ErrorKind::UnknownName {
                    name: name.to_owned(),
                    suggestions: Vec::new(),
                },
                format!("there is no function named '{name}'"),
            ),
        )
    })?;
    engine::run_expression(py, &workspace, move |ctx| {
        let arguments = operands
            .into_iter()
            .map(|operand| operand.resolve(ctx))
            .collect::<Result<Vec<_>, _>>()?;
        ctx.construct(function, &arguments)
    })
    .and_then(|value| value.into_py_any(py))
}

/// `_verin._panic(message)`: panics inside an engine call, to test that a
/// bug in Verin surfaces as `InternalError` without printing to stderr.
#[pyfunction]
pub(crate) fn _panic(py: Python<'_>, message: String) -> PyResult<()> {
    let workspace = workspaces::current(py)?;
    engine::run(py, &workspace, move |_| -> Result<(), Error> {
        panic!("{message}")
    })
}
