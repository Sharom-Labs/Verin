//! Functions and their calls: `Function("q1")` declares an undefined
//! function in the current workspace (a symbol whose domain is the set
//! `Functions(codomain, arity)`, so it shares the symbol table: one name
//! means one symbol, and redefining it differently raises `NameConflict`);
//! calling any `Function` builds a call (`q1(t)`, `sin(x)`); a
//! `FunctionCall` has `.function` and `.arguments`.

use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use pyo3::types::PyTuple;
use pyo3::{IntoPyObjectExt, PyClassInitializer};
use verin::{Ctx, Error, Expr, Integer as ExactInteger, NodeView, SymbolOptions};

use crate::classes::{Function, FunctionCall};
use crate::conversion::{Handle, Operand, operand, python_integer};
use crate::expression::Expression;
use crate::{decorations, engine, workspaces};

/// `Functions(codomain, arity)`, with `Complexes` and `tuple()` (any
/// number of arguments) as defaults.
fn function_space(
    ctx: &Ctx<'_>,
    codomain: Option<Expr>,
    arity: Option<ExactInteger>,
) -> Result<Expr, Error> {
    let registry = ctx.registry();
    let named = |name: &str| {
        registry.function(name).ok_or_else(|| {
            Error::new(
                verin::ErrorKind::Internal,
                format!("the set {name} is not registered"),
            )
        })
    };
    let codomain = match codomain {
        Some(set) => set,
        None => ctx.construct(named("Complexes")?, &[])?,
    };
    let arity = match arity {
        Some(n) => ctx.integer(n)?,
        None => ctx.construct_builtin(verin::BuiltinFunction::Tuple, &[])?,
    };
    ctx.construct(named("Functions")?, &[codomain, arity])
}

#[pymethods]
impl Function {
    /// `Function(name, decorations=None, arity=None, codomain=None)`: the
    /// undefined function with this name and decorations in the current
    /// workspace, declared if new. `arity` fixes the number of arguments
    /// (any by default); its values lie in `codomain` (`Complexes` by
    /// default). A name already used for a symbol, or for a function
    /// declared differently, raises `NameConflict`.
    #[new]
    #[pyo3(signature = (name, decorations=None, arity=None, codomain=None))]
    fn new(
        py: Python<'_>,
        name: &str,
        decorations: Option<&Bound<'_, PyAny>>,
        arity: Option<&Bound<'_, PyAny>>,
        codomain: Option<PyRef<'_, Expression>>,
    ) -> PyResult<PyClassInitializer<Function>> {
        let workspace = workspaces::current(py)?;
        let decorations = match decorations {
            Some(object) if !object.is_none() => decorations::from_python(object)?,
            _ => Default::default(),
        };
        let arity = match arity {
            Some(object) if !object.is_none() => match python_integer(object)? {
                Some(n) if !n.is_negative() => Some(n),
                _ => {
                    return Err(PyTypeError::new_err(
                        "arity must be a nonnegative int, or None for any number of arguments",
                    ));
                }
            },
            _ => None,
        };
        let codomain = codomain.map(|set| Handle::of(&set, &workspace));
        let handle = engine::run(py, &workspace, move |ctx| {
            let codomain = codomain.map(|set| set.resolve(ctx)).transpose()?;
            let options = SymbolOptions {
                decorations,
                domain: Some(function_space(ctx, codomain, arity)?),
            };
            ctx.symbol(name, options)
        })?;
        Ok(PyClassInitializer::from(Expression::new(handle, workspace)).add_subclass(Function {}))
    }

    /// `f(*arguments)`: the call of this function on expressions or ints.
    #[pyo3(signature = (*arguments))]
    fn __call__(slf: &Bound<'_, Self>, arguments: &Bound<'_, PyTuple>) -> PyResult<Py<PyAny>> {
        let py = slf.py();
        let own = slf.as_super().get();
        let operands = arguments
            .iter()
            .map(|argument| {
                operand(&argument, &own.workspace)?.ok_or_else(|| {
                    PyTypeError::new_err(format!(
                        "a function takes expressions and ints, not {}",
                        argument
                            .get_type()
                            .name()
                            .map(|name| name.to_string())
                            .unwrap_or_default()
                    ))
                })
            })
            .collect::<PyResult<Vec<Operand>>>()?;
        let head = own.handle;
        engine::run_expression(py, &own.workspace, move |ctx| {
            let arguments = operands
                .into_iter()
                .map(|operand| operand.resolve(ctx))
                .collect::<Result<Vec<_>, _>>()?;
            ctx.apply(head, &arguments)
        })
    }
}

/// The function and arguments of a call (through a guard).
fn parts(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => Ok((ctx.function_value(function)?, arguments.to_vec())),
        NodeView::Apply { head, arguments } => Ok((head, arguments.to_vec())),
        NodeView::Guarded { value, .. } => parts(ctx, value),
        _ => Err(Error::new(
            verin::ErrorKind::InvalidArgument {
                parameter: "self".into(),
            },
            "this value is not a function call",
        )),
    }
}

#[pymethods]
impl FunctionCall {
    /// The function called: `sin` for `sin(x)`, `q` for `q(t)`.
    #[getter]
    fn function(slf: &Bound<'_, Self>) -> PyResult<Py<PyAny>> {
        let own = slf.as_super().get();
        let handle = own.handle;
        engine::run_expression(slf.py(), &own.workspace, move |ctx| {
            Ok(parts(ctx, handle)?.0)
        })
    }

    /// The arguments, as a tuple.
    #[getter]
    fn arguments(slf: &Bound<'_, Self>) -> PyResult<Py<PyAny>> {
        let py = slf.py();
        let own = slf.as_super().get();
        let handle = own.handle;
        let arguments = engine::run(py, &own.workspace, move |ctx| {
            let (_, arguments) = parts(ctx, handle)?;
            arguments
                .into_iter()
                .map(|argument| crate::classes::Described::of(ctx, argument))
                .collect::<Result<Vec<_>, _>>()
        })?;
        let objects = arguments
            .into_iter()
            .map(|described| described.wrap(py, own.workspace.clone()))
            .collect::<PyResult<Vec<_>>>()?;
        PyTuple::new(py, objects)?.into_py_any(py)
    }
}
