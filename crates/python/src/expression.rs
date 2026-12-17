//! The `Expression` class: a 64-bit handle plus the fixed native fast paths
//! (operators, equality, hashing, printing). Generated methods are copied
//! onto it by `cedar/__init__.py`.

use cedar::{Ctx, Error, ErrorKind, Expr, Integer, PrintingOperations, ToTextForm, ToTextOptions};
use pyo3::IntoPyObjectExt;
use pyo3::basic::CompareOp;
use pyo3::prelude::*;

use crate::conversion;
use crate::{engine, errors};

/// Every mathematical object. Values are immutable and interned, so `==`
/// is structural and cheap.
#[pyclass(module = "cedar", name = "Expression", frozen)]
pub(crate) struct Expression {
    pub(crate) handle: Expr,
    /// Python's hash, folded from the content hash when the object is made
    /// (a stored field, so `hash` costs no engine lookup).
    hash: u64,
}

impl From<Expr> for Expression {
    fn from(handle: Expr) -> Expression {
        // Every handle reaching Python comes from the current workspace; a
        // foreign one would hash by its bits, consistent with `==`.
        let hash = match engine::workspace().content_hash(handle) {
            Ok(hash) => (hash as u64) ^ ((hash >> 64) as u64),
            Err(_) => handle.to_bits(),
        };
        Expression { handle, hash }
    }
}

#[derive(Clone, Copy)]
enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    Power,
}

fn minus_one(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(-1))
}

impl Arithmetic {
    /// Subtraction is adding the product with -1; division is multiplying
    /// by the power -1.
    fn apply(self, ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
        match self {
            Arithmetic::Add => ctx.add(a, b),
            Arithmetic::Subtract => ctx.add(a, ctx.multiply(minus_one(ctx)?, b)?),
            Arithmetic::Multiply => ctx.multiply(a, b),
            Arithmetic::Divide => ctx.multiply(a, ctx.power(b, minus_one(ctx)?)?),
            Arithmetic::Power => ctx.power(a, b),
        }
    }
}

impl Expression {
    fn arithmetic(
        &self,
        py: Python<'_>,
        other: &Bound<'_, PyAny>,
        operation: Arithmetic,
        reflected: bool,
    ) -> PyResult<Py<PyAny>> {
        let Some(other) = conversion::operand(other)? else {
            return Ok(py.NotImplemented());
        };
        let own = self.handle;
        let result = engine::run_attached(py, move |ctx| {
            let other = other.resolve(ctx)?;
            let (a, b) = if reflected {
                (other, own)
            } else {
                (own, other)
            };
            operation.apply(ctx, a, b)
        })?;
        Expression::from(result).into_py_any(py)
    }

    fn text(&self, py: Python<'_>, form: Option<ToTextForm>) -> PyResult<String> {
        let e = self.handle;
        engine::run(py, move |ctx| ctx.to_text(e, ToTextOptions { form }))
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
    fn __add__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, Arithmetic::Add, false)
    }

    fn __radd__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, Arithmetic::Add, true)
    }

    fn __sub__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, Arithmetic::Subtract, false)
    }

    fn __rsub__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, Arithmetic::Subtract, true)
    }

    fn __mul__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, Arithmetic::Multiply, false)
    }

    fn __rmul__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, Arithmetic::Multiply, true)
    }

    fn __truediv__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, Arithmetic::Divide, false)
    }

    fn __rtruediv__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
        self.arithmetic(py, other, Arithmetic::Divide, true)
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
        self.arithmetic(py, other, Arithmetic::Power, false)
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
        self.arithmetic(py, other, Arithmetic::Power, true)
    }

    fn __neg__(&self, py: Python<'_>) -> PyResult<Expression> {
        let e = self.handle;
        engine::run_attached(py, move |ctx| ctx.multiply(minus_one(ctx)?, e)).map(Expression::from)
    }

    fn __pos__(slf: Py<Self>) -> Py<Self> {
        slf
    }

    /// Structural: handles are interned, so equal structure is an equal
    /// handle. Equations are `a.equal_to(b)`.
    fn __richcmp__(&self, py: Python<'_>, other: &Bound<'_, PyAny>, op: CompareOp) -> Py<PyAny> {
        let Ok(other) = other.cast::<Expression>() else {
            return py.NotImplemented();
        };
        let equal = self.handle == other.get().handle;
        match op {
            CompareOp::Eq => equal.into_py_any(py).unwrap_or_else(|_| py.None()),
            CompareOp::Ne => (!equal).into_py_any(py).unwrap_or_else(|_| py.None()),
            _ => py.NotImplemented(),
        }
    }

    /// From the content hash: the same on every run for the same build.
    fn __hash__(&self) -> u64 {
        self.hash
    }

    /// The readable one-line form.
    fn __str__(&self, py: Python<'_>) -> PyResult<String> {
        self.text(py, None)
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

    /// LaTeX source.
    fn to_latex(&self, py: Python<'_>) -> PyResult<String> {
        self.text(py, Some(ToTextForm::Latex))
    }
}
