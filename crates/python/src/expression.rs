//! The `Expression` class: a 64-bit handle and its workspace, plus the
//! fixed native fast paths (operators, comparisons, hashing, printing).
//! Generated methods are copied onto it by `verin/__init__.py`; the
//! subclasses are in [`crate::classes`].

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use pyo3::IntoPyObjectExt;
use pyo3::basic::CompareOp;
use pyo3::exceptions::PyAttributeError;
use pyo3::prelude::*;
use pyo3::types::PyString;
use verin::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, Integer, NodeKind, ToTextForm,
};

use crate::conversion;
use crate::workspaces::Workspace;
use crate::{engine, errors, numeric_comparison};

/// Every mathematical object. Expressions are immutable and interned, so
/// comparing two expressions is structural. Each keeps its workspace alive.
#[pyclass(module = "verin", name = "Expression", subclass, frozen)]
pub(crate) struct Expression {
    pub(crate) handle: Expr,
    pub(crate) workspace: Arc<Workspace>,
    /// Cached Python hash (zero means uncached). Only explicit native
    /// numbers use the host's numeric hash instead of a structural hash.
    hash: AtomicU64,
}

/// Keep the usual expression outcome small as it crosses the detached call.
/// Only a resumed operation can produce a dynamic, non-expression value.
enum Evaluation {
    Expression(crate::classes::Described),
    Other(Box<conversion::Output>),
    Unknown,
}

impl Expression {
    pub(crate) fn new(handle: Expr, workspace: Arc<Workspace>) -> Expression {
        Expression {
            handle,
            workspace,
            hash: AtomicU64::new(0),
        }
    }
}

#[cold]
fn dynamic_output(
    ctx: &Ctx<'_>,
    value: verin::Value,
    operation: Option<&str>,
) -> Result<Evaluation, Error> {
    if matches!(operation, Some("always" | "allows" | "sometimes"))
        && matches!(
            value,
            verin::Value::Truth(verin::Truth::Unknown) | verin::Value::Nothing
        )
    {
        return Ok(Evaluation::Unknown);
    }
    conversion::Output::of(ctx, value).map(|output| Evaluation::Other(Box::new(output)))
}

fn minus_one(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(-1))
}

/// Constructs a call of a builtin, with the result's node kind.
#[inline]
fn build(
    ctx: &Ctx<'_>,
    function: BuiltinFunction,
    a: Expr,
    b: Expr,
) -> Result<(Expr, NodeKind), Error> {
    ctx.construct_with_kind(function.id(), &[a, b])
}

fn apply_arithmetic(
    operation: verin::Arithmetic,
    ctx: &Ctx<'_>,
    a: Expr,
    b: Expr,
    right_literal: bool,
) -> Result<(Expr, NodeKind), Error> {
    // Shape and pending are carried by the same facts. Check both before
    // following the matrix and forcing paths, which must keep their order.
    // These fixed Python operators run at an unassumed API boundary.
    let (left, left_kind) = ctx.stored_facts_and_kind(a)?;
    let (right, right_kind) = ctx.stored_facts_and_kind(b)?;
    let shaped = left.domain.shape.is_some() || right.domain.shape.is_some();
    if shaped || (left.bits.0 | right.bits.0) & FactBits::HAS_PENDING != 0 {
        return apply_shaped_or_pending(operation, ctx, a, b, shaped, right_literal);
    }
    // An explicit rounded number is a call. For unforced leaves we
    // already have both kinds, so skip the redundant numeric lookup.
    if (matches!(left_kind, NodeKind::Call(_)) || matches!(right_kind, NodeKind::Call(_)))
        && let Some(value) = verin::rounded_binary(ctx, operation, a, b)?
    {
        return Ok((value, ctx.node_kind(value)?));
    }
    apply_symbolic_binary(operation, ctx, a, b, right_literal)
}

// Keep the forcing and shaped-value dispatch out of the scalar path's frame.
#[inline(never)]
fn apply_shaped_or_pending(
    operation: verin::Arithmetic,
    ctx: &Ctx<'_>,
    a: Expr,
    b: Expr,
    shaped: bool,
    right_literal: bool,
) -> Result<(Expr, NodeKind), Error> {
    if shaped {
        let value =
            verin::matrix_binary(ctx, operation, a, b)?.expect("a matrix operand was observed");
        return Ok((value, ctx.node_kind(value)?));
    }
    let forced_a = ctx.force_tree(a)?;
    let forced_b = ctx.force_tree(b)?;
    if (forced_a, forced_b) != (a, b)
        && let Some(value) = verin::matrix_binary(ctx, operation, forced_a, forced_b)?
    {
        return Ok((value, ctx.node_kind(value)?));
    }
    if let Some(value) = verin::rounded_binary(ctx, operation, forced_a, forced_b)? {
        return Ok((value, ctx.node_kind(value)?));
    }
    apply_symbolic_binary(operation, ctx, forced_a, forced_b, right_literal)
}

#[inline]
fn apply_symbolic_binary(
    operation: verin::Arithmetic,
    ctx: &Ctx<'_>,
    a: Expr,
    b: Expr,
    right_literal: bool,
) -> Result<(Expr, NodeKind), Error> {
    // Subtraction is adding the product with -1; division is multiplying
    // by the power -1.
    use BuiltinFunction::{Add, Multiply, Power};
    let commutative = |function| {
        // Small literal coefficients often occur on the right in Python.
        // The constructor puts scalar numbers first. Offer that order to
        // its settled-call lookup before doing full construction again.
        if right_literal && ctx.compare(a, b).is_gt() {
            build(ctx, function, b, a)
        } else {
            build(ctx, function, a, b)
        }
    };
    match operation {
        verin::Arithmetic::Add => commutative(Add),
        verin::Arithmetic::Subtract => build(ctx, Add, a, ctx.multiply(minus_one(ctx)?, b)?),
        verin::Arithmetic::Multiply => commutative(Multiply),
        verin::Arithmetic::Divide => build(ctx, Multiply, a, ctx.power(b, minus_one(ctx)?)?),
        verin::Arithmetic::Power => build(ctx, Power, a, b),
    }
}

impl Expression {
    fn arithmetic(
        &self,
        py: Python<'_>,
        other: &Bound<'_, PyAny>,
        operation: verin::Arithmetic,
        reflected: bool,
    ) -> PyResult<Py<PyAny>> {
        let Some(other) = conversion::operand(other, &self.workspace)? else {
            return Ok(py.NotImplemented());
        };
        let own = self.handle;
        engine::run_constructed_attached(py, &self.workspace, move |ctx| {
            let right_literal =
                !reflected && matches!(other, conversion::Operand::Integer(_)) && !ctx.recording();
            let other = other.resolve_for_arithmetic(ctx)?;
            let (a, b) = if reflected {
                (other, own)
            } else {
                (own, other)
            };
            apply_arithmetic(operation, ctx, a, b, right_literal)
        })
    }

    /// `self < other` and the other orderings: the condition, undecided.
    fn ordering(
        &self,
        py: Python<'_>,
        other: &Bound<'_, PyAny>,
        relation: BuiltinFunction,
    ) -> PyResult<Py<PyAny>> {
        let Some(other) = conversion::operand(other, &self.workspace)? else {
            return Ok(py.NotImplemented());
        };
        let own = self.handle;
        engine::run_constructed_attached(py, &self.workspace, move |ctx| {
            build(ctx, relation, own, other.resolve(ctx)?)
        })
    }

    fn text(&self, py: Python<'_>, form: Option<ToTextForm>) -> PyResult<String> {
        let e = self.observed(py)?;
        engine::run(py, &self.workspace, move |ctx| {
            verin::format_expression(ctx, e, form)
        })
    }
}

impl Expression {
    fn identity(&self, py: Python<'_>) -> PyResult<Expr> {
        let e = self.observed(py)?;
        self.workspace
            .read()
            .binder_names(e)
            .map(|names| names.map_or(e, |(value, _)| value))
            .map_err(|error| errors::to_python(py, error))
    }

    // Leave the cached hash path with only observation and a load. Hashing
    // an expression for the first time may require numeric conversion.
    #[cold]
    #[inline(never)]
    fn compute_hash(&self, py: Python<'_>, e: Expr) -> PyResult<isize> {
        let (number, structural) = engine::run_attached(py, &self.workspace, move |ctx| {
            let e = verin::binder::names(ctx, e)?.map_or(e, |(value, _)| value);
            Ok((
                numeric_comparison::Number::read(ctx, e)?,
                ctx.content_hash(e),
            ))
        })?;
        let numeric = number.map(|n| n.hash(py)).transpose()?.flatten();
        let hash = numeric.unwrap_or(((structural as u64) ^ ((structural >> 64) as u64)) as isize);
        let hash = if hash == -1 { -2 } else { hash };
        self.hash.store(hash as u64, Ordering::Relaxed);
        Ok(hash)
    }

    #[inline]
    fn observed(&self, py: Python<'_>) -> PyResult<Expr> {
        let e = self.handle;
        let pending = self
            .workspace
            .read()
            .has_pending(e)
            .map_err(|error| errors::to_python(py, error))?;
        if pending {
            self.observe_pending(py, e)
        } else {
            Ok(e)
        }
    }

    // Published values need only a handle lookup. A pending value needs a
    // detached engine call, which does not belong to that lookup's frame.
    #[cold]
    #[inline(never)]
    fn observe_pending(&self, py: Python<'_>, e: Expr) -> PyResult<Expr> {
        engine::run(py, &self.workspace, move |ctx| match ctx.force_tree(e) {
            Err(verin::Error {
                kind: verin::ErrorKind::Incomplete { expression, .. },
                ..
            }) => Ok(expression),
            outcome => outcome,
        })
    }
}

const FORMS: [&str; 3] = ["pretty", "latex", "code"];

/// A form name, exactly; a misspelling raises `UnknownName`.
fn form(py: Python<'_>, name: Option<&str>) -> PyResult<Option<ToTextForm>> {
    let Some(name) = name else { return Ok(None) };
    ToTextForm::from_name(name).map(Some).ok_or_else(|| {
        let suggestions: Vec<String> = FORMS
            .iter()
            .filter(|form| form.chars().next() == name.chars().next())
            .map(|form| form.to_string())
            .collect();
        let hint = match suggestions.as_slice() {
            [only] => format!("did you mean '{only}'? "),
            _ => String::new(),
        };
        errors::to_python(
            py,
            Error::new(
                ErrorKind::UnknownName {
                    name: name.to_string(),
                    suggestions,
                },
                format!(
                    "there is no form named '{name}'; {hint}the forms are 'pretty', 'latex', and 'code' (or None for one line)"
                ),
            ),
        )
    })
}

#[pymethods]
impl Expression {
    fn __getattr__(slf: &Bound<'_, Self>, name: &Bound<'_, PyString>) -> PyResult<Py<PyAny>> {
        let class = slf.get_type().name()?;
        if matches!(name.to_str(), Ok("determinant")) {
            let error = PyAttributeError::new_err(format!(
                "{class} has no attribute {name:?}; did you mean 'det'?"
            ));
            // Keep the missing name but do not let Python's generic hint
            // search this instance for a different, unrelated method.
            let value = error.value(slf.py());
            value.setattr("name", name)?;
            value.setattr("obj", slf.py().None())?;
            return Err(error);
        }
        Err(PyAttributeError::new_err(format!(
            "{class} has no attribute {name:?}"
        )))
    }

    fn __add__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, verin::Arithmetic::Add, false)
    }

    fn __radd__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, verin::Arithmetic::Add, true)
    }

    fn __sub__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, verin::Arithmetic::Subtract, false)
    }

    fn __rsub__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, verin::Arithmetic::Subtract, true)
    }

    fn __mul__(slf: &Bound<'_, Self>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        if other.is_instance_of::<crate::classes::Transform>()
            && !slf.as_any().is_instance_of::<crate::classes::Transform>()
        {
            return Err(pyo3::exceptions::PyTypeError::new_err(
                "Verin applies transforms on the left: write R * v. A row-vector chain v * A * B becomes B * A * v",
            ));
        }
        slf.get()
            .arithmetic(slf.py(), other, verin::Arithmetic::Multiply, false)
    }

    fn __rmul__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, verin::Arithmetic::Multiply, true)
    }

    fn __truediv__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, verin::Arithmetic::Divide, false)
    }

    fn __rtruediv__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, verin::Arithmetic::Divide, true)
    }

    fn __pow__(
        &self,
        py: Python<'_>,
        other: &Bound<'_, PyAny>,
        modulo: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        if modulo.is_some_and(|m| !m.is_none()) {
            return Ok(py.NotImplemented());
        }
        self.arithmetic(py, other, verin::Arithmetic::Power, false)
    }

    fn __rpow__(
        &self,
        py: Python<'_>,
        other: &Bound<'_, PyAny>,
        modulo: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Py<PyAny>> {
        if modulo.is_some_and(|m| !m.is_none()) {
            return Ok(py.NotImplemented());
        }
        self.arithmetic(py, other, verin::Arithmetic::Power, true)
    }

    fn __neg__(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let e = self.handle;
        engine::run_constructed_attached(py, &self.workspace, move |ctx| {
            apply_arithmetic(verin::Arithmetic::Multiply, ctx, minus_one(ctx)?, e, false)
        })
    }

    /// Python's `abs(e)`: the magnitude `|e|` (the operation `magnitude`).
    fn __abs__(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let e = self.handle;
        engine::run_constructed_attached(py, &self.workspace, move |ctx| {
            ctx.construct_with_kind(BuiltinFunction::Magnitude.id(), &[e])
        })
    }

    fn __pos__(slf: Py<Self>, py: Python<'_>) -> PyResult<Py<Self>> {
        let expression = slf.get();
        expression
            .workspace
            .read()
            .has_pending(expression.handle)
            .map_err(|error| errors::to_python(py, error))?;
        Ok(slf)
    }

    /// Between expressions `==` and `!=` are structural. Plain numbers
    /// compare by exact value, or raise if that cannot be decided. Ordering
    /// builds conditions, as `less_than` and the other relation methods do.
    fn __richcmp__(
        &self,
        py: Python<'_>,
        other: &Bound<'_, PyAny>,
        op: CompareOp,
    ) -> PyResult<Py<PyAny>> {
        let relation = match op {
            CompareOp::Eq | CompareOp::Ne => {
                let equal = if let Ok(other) = other.cast::<Expression>() {
                    self.identity(py)? == other.get().identity(py)?
                } else if let Some(host) = numeric_comparison::HostNumber::read(other)? {
                    let e = self.observed(py)?;
                    engine::run_attached(py, &self.workspace, move |ctx| {
                        numeric_comparison::compare(ctx, e, host)
                    })?
                    .map_or_else(|| Err(errors::undecidable_comparison(py)?), Ok)?
                } else {
                    return Ok(py.NotImplemented());
                };
                return (equal == matches!(op, CompareOp::Eq)).into_py_any(py);
            }
            CompareOp::Lt => BuiltinFunction::Less,
            CompareOp::Le => BuiltinFunction::LessOrEqual,
            CompareOp::Gt => BuiltinFunction::Greater,
            CompareOp::Ge => BuiltinFunction::GreaterOrEqual,
        };
        self.ordering(py, other, relation)
    }

    /// Explicit numbers hash like Python numbers of the same exact value.
    fn __hash__(&self, py: Python<'_>) -> PyResult<isize> {
        let e = self.observed(py)?;
        let stored = self.hash.load(Ordering::Relaxed);
        if stored != 0 {
            return Ok(stored as isize);
        }
        self.compute_hash(py, e)
    }

    /// Whether the computation is still pending, without computing it.
    #[getter]
    fn is_deferred(&self, py: Python<'_>) -> PyResult<bool> {
        let e = self.handle;
        engine::run_attached(py, &self.workspace, move |ctx| ctx.is_deferred(e))
    }

    /// Computes pending operations, continues stopped calls, releases holds, and finishes compact exact arithmetic.
    fn evaluate(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let handle = self.handle;
        let output = engine::run(py, &self.workspace, move |ctx| {
            let (outcome, operation) = verin::evaluate_dynamic(ctx, handle)?;
            match outcome {
                verin::CallOutcome::Value(verin::Value::Expr(e))
                | verin::CallOutcome::Incomplete(e) => {
                    crate::classes::Described::of(ctx, e).map(Evaluation::Expression)
                }
                verin::CallOutcome::Value(value) => {
                    dynamic_output(ctx, value, operation.as_deref())
                }
            }
        })?;
        match output {
            Evaluation::Expression(e) => e.wrap(py, self.workspace.clone()),
            Evaluation::Other(output) => output.into_python(py, &self.workspace),
            Evaluation::Unknown => Ok(py.import("verin._predicates")?.getattr("Unknown")?.unbind()),
        }
    }

    /// The readable one-line form.
    fn __str__(&self, py: Python<'_>) -> PyResult<String> {
        self.text(py, None)
    }

    #[allow(clippy::type_complexity)] // pickle protocol: (callable, (bytes,))
    fn __reduce__<'py>(
        &self,
        py: Python<'py>,
    ) -> PyResult<(Bound<'py, PyAny>, (Bound<'py, pyo3::types::PyBytes>,))> {
        let restore = py.import("verin._verin")?.getattr("_unpickle_expression")?;
        Ok((restore, (crate::storage::pickle_expression(py, self)?,)))
    }

    /// Exact Python: `eval(repr(e)) == e` with your names in scope.
    fn __repr__(&self, py: Python<'_>) -> PyResult<String> {
        self.text(py, Some(ToTextForm::Code))
    }

    /// Prints the expression and returns it unchanged, so it fits anywhere
    /// in a chain. Forms: one line (default), "pretty", "latex", "code".
    #[pyo3(signature = (form=None))]
    fn print(slf: Py<Self>, py: Python<'_>, form: Option<&str>) -> PyResult<Py<Self>> {
        let form = self::form(py, form)?;
        let text = slf.get().text(py, form)?;
        py.import("builtins")?.getattr("print")?.call1((text,))?;
        Ok(slf)
    }

    /// Display math for IPython and other LaTeX-aware notebooks.
    fn _repr_latex_(&self, py: Python<'_>) -> PyResult<String> {
        Ok(format!("$$\n{}\n$$", self.to_latex(py)?))
    }

    /// marimo prefers Markdown over LaTeX. This wrapper can append notebook
    /// annotations below the math without changing the LaTeX or plain forms.
    fn _repr_markdown_(&self, py: Python<'_>) -> PyResult<String> {
        self._repr_latex_(py)
    }

    /// LaTeX source.
    fn to_latex(&self, py: Python<'_>) -> PyResult<String> {
        self.text(py, Some(ToTextForm::Latex))
    }
}
