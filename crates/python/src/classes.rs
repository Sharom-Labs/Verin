//! The Python class tree (docs/design/expressions-and-types.md): every
//! value is an `Expression`, wrapped in the most specific class for its
//! node. Classes so far:
//!
//! ```text
//! Expression
//! ├── Number
//! │   ├── Integer
//! │   └── Rational
//! ├── Symbol
//! ├── InfiniteValue
//! ├── Function
//! │   └── Operator
//! ├── FunctionCall
//! ├── Condition
//! ├── SetExpression
//! ├── Matrix
//! └── Solution
//! ```
//!
//! Sums, products, and powers stay plain `Expression`s. A guarded value
//! takes the class of the value it guards, so `x/x` (`1  (x ≠ 0)`) is an
//! `Integer` and a guarded condition is still a `Condition`.

use std::sync::{Arc, OnceLock};

use pyo3::PyClassInitializer;
use pyo3::prelude::*;
use verin::{BuiltinFunction, Ctx, Error, Expr, FunctionId, NodeKind, NodeView};

use crate::expression::Expression;
use crate::workspaces::Workspace;

/// Which class wraps a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Expression,
    LazyExpression,
    LazyMatrix,
    PolynomialRing,
    Ring,
    Field,
    RingElement,
    Indeterminate,
    LazySolution,
    LazyRowReduction,
    LazySubspace,
    LazySeriesExpansion,
    Integer,
    Rational,
    Float,
    Approximation,
    NamedConstant,
    ComplexInterval,
    NoLimit,
    Rule,
    SequencePatternVariable,
    Symbol,
    InfiniteValue,
    Function,
    Operator,
    FunctionCall,
    Condition,
    SetExpression,
    Interval,
    FiniteSet,
    ImageSet,
    MathSequence,
    Subspace,
    RowReduction,
    Eigenspace,
    EigenDecomposition,
    JordanDecomposition,
    SVDDecomposition,
    PolarDecomposition,
    SchurDecomposition,
    HessenbergDecomposition,
    HermiteDecomposition,
    SmithDecomposition,
    CholeskyDecomposition,
    QRDecomposition,
    RankDecomposition,
    LDLDecomposition,
    LUDecomposition,
    SeriesExpansion,
    Matrix,
    Vector,
    Covector,
    Point,
    Frame,
    Coordinates,
    Curve,
    Rotation,
    RigidTransform,
    AffineTransform,
    Solution,
    OffsetScale,
}

#[pyclass(module = "verin", extends = SetExpression, frozen, weakref)]
pub(crate) struct PolynomialRing {}
#[pyclass(module="verin",name="_RingElement",extends=Expression,subclass,frozen)]
pub(crate) struct RingElement {}
#[pyclass(module="verin",extends=RingElement,frozen)]
pub(crate) struct Indeterminate {}

// PyO3 uses single native inheritance. The public Python LazyExpression
// marker registers these wrappers so each retains its concrete result class.
macro_rules! lazy_class {
    ($name:ident, $base:ty) => {
        #[pyclass(module = "verin._verin", extends = $base, frozen)]
        pub(crate) struct $name {}

        #[pymethods]
        impl $name {
            fn __iter__(slf: &Bound<'_, Self>) -> PyResult<crate::computation::StepIterator> {
                Ok(crate::computation::StepIterator::new(
                    slf.cast::<Expression>()?.get(),
                    Default::default(),
                ))
            }

            /// Observes the invocation and returns the recorded steps.
            #[pyo3(signature = (*, budget = None))]
            fn describe(
                slf: &Bound<'_, Self>,
                py: Python<'_>,
                budget: Option<&Bound<'_, PyAny>>,
            ) -> PyResult<Py<PyAny>> {
                let budget = crate::conversion::call_budget(budget)?;
                let iterator = Py::new(
                    py,
                    crate::computation::StepIterator::new(slf.cast::<Expression>()?.get(), budget),
                )?;
                py.get_type::<pyo3::types::PyTuple>()
                    .call1((iterator,))
                    .map(Bound::unbind)
            }
        }
    };
}

lazy_class!(_LazyExpression, Expression);
lazy_class!(_LazyMatrix, Matrix);
lazy_class!(_LazySolution, Solution);
lazy_class!(_LazyRowReduction, RowReduction);
lazy_class!(_LazySubspace, Subspace);
lazy_class!(_LazySeriesExpansion, SeriesExpansion);

/// A series value with known coefficients and a remainder (or deferred coefficients).
#[pyclass(module = "verin", extends = Expression, subclass, frozen)]
pub(crate) struct SeriesExpansion {}

/// Every number.
#[pyclass(module = "verin", name = "Number", extends = Expression, subclass, frozen)]
pub(crate) struct Number {}

/// An exact integer.
#[pyclass(module = "verin", name = "Integer", extends = Number, frozen)]
pub(crate) struct Integer {}

/// An exact rational that is not an integer, in lowest terms.
#[pyclass(module = "verin", name = "Rational", extends = Number, frozen)]
pub(crate) struct Rational {}

/// A correctly rounded binary floating-point value.
#[pyclass(module = "verin", name = "Float", extends = Number, frozen)]
pub(crate) struct Float {}

#[pymethods]
impl Float {
    fn __float__(slf: &Bound<'_, Self>) -> PyResult<f64> {
        let expression = slf.cast::<Expression>()?.get();
        let handle = expression.handle;
        let py = slf.py();
        let ratio = crate::engine::run(py, &expression.workspace, move |ctx| {
            verin::float_ratio(ctx, handle)
        })?;
        let numerator = crate::conversion::host_integer(py, ratio.numerator())?;
        let denominator = crate::conversion::host_integer(py, ratio.denominator())?;
        // Python's integer division rounds the exact ratio directly to a
        // double, including subnormals, without rounding either operand.
        numerator.div(denominator)?.extract()
    }
}

/// A number known to guaranteed digits.
#[pyclass(module = "verin", name = "Approximation", extends = Number, frozen)]
pub(crate) struct Approximation {}

/// An exact named number such as `pi`, `E`, or `I`.
#[pyclass(module = "verin", extends = Number, frozen)]
pub(crate) struct NamedConstant {}

/// The rectangle given by a real and an imaginary interval.
#[pyclass(module = "verin", extends = Expression, frozen)]
pub(crate) struct ComplexInterval {}

/// A proved nonexistence result, with evidence rather than an exception.
#[pyclass(module = "verin", extends = Expression, frozen)]
pub(crate) struct NoLimit {}

/// An expression binding a pattern, its replacement, and a condition.
#[pyclass(module = "verin", extends = Expression, frozen)]
pub(crate) struct Rule {}

#[pyclass(module = "verin", extends = Expression, frozen)]
pub(crate) struct SequencePatternVariable {}

/// A value in its domain (by default `Complexes`).
#[pyclass(module = "verin", name = "Symbol", extends = Expression, frozen)]
pub(crate) struct Symbol {}

/// `infinity`, `-infinity`, or `complex_infinity`: not a `Number`.
#[pyclass(module = "verin", name = "InfiniteValue", extends = Expression, frozen)]
pub(crate) struct InfiniteValue {}

/// A function as a value, such as `sin` itself.
#[pyclass(module = "verin", name = "Function", extends = Expression, subclass, frozen)]
pub(crate) struct Function {}

/// A formula mapping functions to functions.
#[pyclass(module = "verin", name = "Operator", extends = Function, frozen)]
pub(crate) struct Operator {}

/// A function applied to arguments, such as `sin(x)`.
#[pyclass(module = "verin", name = "FunctionCall", extends = Expression, frozen)]
pub(crate) struct FunctionCall {}

/// Relations, logic, quantifiers, and `Condition.true` and `Condition.false`.
#[pyclass(module = "verin", name = "Condition", extends = Expression, frozen)]
pub(crate) struct Condition {}

/// Any set: `Reals`, `Interval(0, 1)`, ...
#[pyclass(module = "verin", name = "SetExpression", extends = Expression, subclass, frozen)]
pub(crate) struct SetExpression {
    kind: Kind,
}

#[pymethods]
impl SetExpression {
    fn __sub__(&self, _other: &Bound<'_, PyAny>) -> PyResult<()> {
        Err(pyo3::exceptions::PyTypeError::new_err(
            "use A.difference(B) to subtract sets",
        ))
    }

    fn __rsub__(&self, other: &Bound<'_, PyAny>) -> PyResult<()> {
        self.__sub__(other)
    }

    #[getter]
    fn _is_ring(&self) -> bool {
        matches!(self.kind, Kind::Ring | Kind::Field | Kind::PolynomialRing)
    }
    #[getter]
    fn _is_field(&self) -> bool {
        self.kind == Kind::Field
    }
}

/// A real interval, with optional open endpoints.
#[pyclass(module = "verin", name = "Interval", extends = SetExpression, frozen)]
pub(crate) struct Interval {}

/// An explicitly listed set of elements.
#[pyclass(module = "verin", name = "FiniteSet", extends = SetExpression, frozen)]
pub(crate) struct FiniteSet {}

/// The image of one or more parameters over their declared domains.
#[pyclass(module = "verin", extends = SetExpression, frozen)]
pub(crate) struct ImageSet {}

/// An explicit matrix: `Matrix([[1, 2], [3, 4]])` (its constructor is set
/// from Python). `*` is the matrix product.
///
/// Deferred operations
/// -------------------
/// `inverse()`, `det()`, `exp(A)` and integer powers defer work.
/// Shapes are checked immediately; `evaluate()` forces a result now.
#[pyclass(module = "verin", name = "Matrix", extends = Expression, subclass, frozen)]
pub(crate) struct Matrix {}

/// A displacement, not a row or column matrix.
#[pyclass(module = "verin", extends = Expression, frozen)]
pub(crate) struct Vector {}

/// A covector, such as the differential of a scalar field.
#[pyclass(module = "verin", extends = Expression, frozen)]
pub(crate) struct Covector {}

/// A position in a frame.
#[pyclass(module = "verin", extends = Expression, frozen)]
pub(crate) struct Point {}

/// A coordinate frame.
#[pyclass(module = "verin", extends = Expression, frozen)]
pub(crate) struct Frame {}

#[pyclass(module = "verin", extends = Expression, frozen)]
pub(crate) struct Coordinates {}

/// An oriented parametric curve.
#[pyclass(module = "verin", extends = Expression, frozen)]
pub(crate) struct Curve {}

#[pyclass(module = "verin", extends = Expression, subclass, frozen)]
pub(crate) struct Transform {}

#[pyclass(module = "verin", extends = Transform, subclass, frozen)]
pub(crate) struct AffineTransform {}

#[pyclass(module = "verin", extends = AffineTransform, subclass, frozen)]
pub(crate) struct RigidTransform {}

#[pyclass(module = "verin", extends = RigidTransform, frozen)]
pub(crate) struct Rotation {}

/// Everything `solve` returns: cases covering every parameter value, each
/// a set of solutions (its accessors are set from Python).
#[pyclass(module = "verin", name = "Solution", extends = Expression, subclass, frozen)]
pub(crate) struct Solution {}

/// Affine scale; its methods are generated from the units declarations.
#[pyclass(module = "verin", name = "_OffsetScale", extends = Expression, frozen)]
pub(crate) struct OffsetScale {}

#[pyclass(module = "verin", extends = Expression, subclass, frozen)]
pub(crate) struct MathSequence {}

#[pyclass(module = "verin", extends = Expression, subclass, frozen)]
pub(crate) struct Subspace {}

#[pyclass(module = "verin", extends = Expression, subclass, frozen)]
pub(crate) struct RowReduction {}

#[pyclass(module = "verin", extends = Subspace, subclass, frozen)]
pub(crate) struct Eigenspace {}

#[pyclass(module = "verin", extends = Expression, subclass, frozen)]
pub(crate) struct MatrixDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct EigenDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct JordanDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct LUDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct LDLDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct RankDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct QRDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct CholeskyDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct SmithDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct HermiteDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct HessenbergDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct SchurDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct PolarDecomposition {}

#[pyclass(module = "verin", extends = MatrixDecomposition, subclass, frozen)]
pub(crate) struct SVDDecomposition {}

/// A result handle with its class, decided inside the engine call.
pub(crate) struct Described {
    handle: Expr,
    kind: Kind,
}

impl Described {
    pub(crate) fn of(ctx: &Ctx<'_>, handle: Expr) -> Result<Described, Error> {
        Ok(Described {
            handle,
            kind: kind_of(ctx, handle)?,
        })
    }

    /// Reuse the declaration when the returned pending value is for this
    /// operation. Eager, stopped, and budgeted results still classify normally.
    pub(crate) fn of_publication(
        ctx: &Ctx<'_>,
        handle: Expr,
        operation: verin::OperationId,
        declaration: verin::PendingClass,
    ) -> Result<Self, Error> {
        let kind = if ctx.pending_operation(handle)? == Some(operation) {
            if ctx.facts(handle)?.domain.shape.is_some() {
                Kind::LazyMatrix
            } else {
                pending_class(declaration)
            }
        } else {
            kind_of(ctx, handle)?
        };
        Ok(Self { handle, kind })
    }

    /// The diagnostic expression of an interrupted predicate is not truthy.
    pub(crate) fn undecided(handle: Expr) -> Self {
        Self {
            handle,
            kind: Kind::Condition,
        }
    }

    /// For a handle whose node kind is known (construction returns it).
    #[inline]
    pub(crate) fn with_kind(
        ctx: &Ctx<'_>,
        (handle, node): (Expr, NodeKind),
    ) -> Result<Described, Error> {
        Ok(Described {
            handle,
            kind: classify(ctx, handle, node)?,
        })
    }

    pub(crate) fn wrap(self, py: Python<'_>, workspace: Arc<Workspace>) -> PyResult<Py<PyAny>> {
        wrap(py, workspace, self.handle, self.kind)
    }
}

/// The Python object for a handle in `workspace`, in the class for `kind`.
pub(crate) fn wrap(
    py: Python<'_>,
    workspace: Arc<Workspace>,
    handle: Expr,
    kind: Kind,
) -> PyResult<Py<PyAny>> {
    let expression = Expression::new(handle, workspace);
    if matches!(kind, Kind::Expression) {
        return any(Py::new(py, expression));
    }
    wrap_class(py, expression, kind)
}

#[inline(never)]
fn wrap_class(py: Python<'_>, expression: Expression, kind: Kind) -> PyResult<Py<PyAny>> {
    let base = PyClassInitializer::from(expression);
    match kind {
        Kind::PolynomialRing => any(Py::new(
            py,
            base.add_subclass(SetExpression { kind })
                .add_subclass(PolynomialRing {}),
        )),
        Kind::RingElement => any(Py::new(py, base.add_subclass(RingElement {}))),
        Kind::Indeterminate => any(Py::new(
            py,
            base.add_subclass(RingElement {})
                .add_subclass(Indeterminate {}),
        )),
        Kind::Expression => unreachable!("base expressions are wrapped before subclass dispatch"),
        Kind::SeriesExpansion => any(Py::new(py, base.add_subclass(SeriesExpansion {}))),
        Kind::LazySeriesExpansion => any(Py::new(
            py,
            base.add_subclass(SeriesExpansion {})
                .add_subclass(_LazySeriesExpansion {}),
        )),
        Kind::LazyExpression => any(Py::new(py, base.add_subclass(_LazyExpression {}))),
        Kind::LazyMatrix => any(Py::new(
            py,
            base.add_subclass(Matrix {}).add_subclass(_LazyMatrix {}),
        )),
        Kind::LazyRowReduction => any(Py::new(
            py,
            base.add_subclass(RowReduction {})
                .add_subclass(_LazyRowReduction {}),
        )),
        Kind::LazySubspace => any(Py::new(
            py,
            base.add_subclass(Subspace {})
                .add_subclass(_LazySubspace {}),
        )),
        Kind::LazySolution => any(Py::new(
            py,
            base.add_subclass(Solution {})
                .add_subclass(_LazySolution {}),
        )),
        Kind::Integer => any(Py::new(
            py,
            base.add_subclass(Number {}).add_subclass(Integer {}),
        )),
        Kind::Rational => any(Py::new(
            py,
            base.add_subclass(Number {}).add_subclass(Rational {}),
        )),
        Kind::Float => any(Py::new(
            py,
            base.add_subclass(Number {}).add_subclass(Float {}),
        )),
        Kind::NamedConstant => any(Py::new(
            py,
            base.add_subclass(Number {}).add_subclass(NamedConstant {}),
        )),
        Kind::Approximation => any(Py::new(
            py,
            base.add_subclass(Number {}).add_subclass(Approximation {}),
        )),
        Kind::ComplexInterval => any(Py::new(py, base.add_subclass(ComplexInterval {}))),
        Kind::NoLimit => any(Py::new(py, base.add_subclass(NoLimit {}))),
        Kind::Rule => any(Py::new(py, base.add_subclass(Rule {}))),
        Kind::SequencePatternVariable => {
            any(Py::new(py, base.add_subclass(SequencePatternVariable {})))
        }
        Kind::Symbol => any(Py::new(py, base.add_subclass(Symbol {}))),
        Kind::InfiniteValue => any(Py::new(py, base.add_subclass(InfiniteValue {}))),
        Kind::Function => any(Py::new(py, base.add_subclass(Function {}))),
        Kind::Operator => any(Py::new(
            py,
            base.add_subclass(Function {}).add_subclass(Operator {}),
        )),
        Kind::FunctionCall => any(Py::new(py, base.add_subclass(FunctionCall {}))),
        Kind::Condition => any(Py::new(py, base.add_subclass(Condition {}))),
        Kind::SetExpression | Kind::Ring | Kind::Field => {
            any(Py::new(py, base.add_subclass(SetExpression { kind })))
        }
        Kind::Interval => any(Py::new(
            py,
            base.add_subclass(SetExpression { kind })
                .add_subclass(Interval {}),
        )),
        Kind::FiniteSet => any(Py::new(
            py,
            base.add_subclass(SetExpression { kind })
                .add_subclass(FiniteSet {}),
        )),
        Kind::ImageSet => any(Py::new(
            py,
            base.add_subclass(SetExpression { kind })
                .add_subclass(ImageSet {}),
        )),
        Kind::Vector => any(Py::new(py, base.add_subclass(Vector {}))),
        Kind::Covector => any(Py::new(py, base.add_subclass(Covector {}))),
        Kind::Point => any(Py::new(py, base.add_subclass(Point {}))),
        Kind::Frame => any(Py::new(py, base.add_subclass(Frame {}))),
        Kind::Curve => any(Py::new(py, base.add_subclass(Curve {}))),
        Kind::Coordinates => any(Py::new(py, base.add_subclass(Coordinates {}))),
        Kind::Rotation => any(Py::new(
            py,
            base.add_subclass(Transform {})
                .add_subclass(AffineTransform {})
                .add_subclass(RigidTransform {})
                .add_subclass(Rotation {}),
        )),
        Kind::RigidTransform => any(Py::new(
            py,
            base.add_subclass(Transform {})
                .add_subclass(AffineTransform {})
                .add_subclass(RigidTransform {}),
        )),
        Kind::AffineTransform => any(Py::new(
            py,
            base.add_subclass(Transform {})
                .add_subclass(AffineTransform {}),
        )),
        Kind::MathSequence => any(Py::new(py, base.add_subclass(MathSequence {}))),
        Kind::RowReduction => any(Py::new(py, base.add_subclass(RowReduction {}))),
        Kind::Subspace => any(Py::new(py, base.add_subclass(Subspace {}))),
        Kind::Eigenspace => any(Py::new(
            py,
            base.add_subclass(Subspace {}).add_subclass(Eigenspace {}),
        )),
        Kind::EigenDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(EigenDecomposition {}),
        )),
        Kind::JordanDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(JordanDecomposition {}),
        )),
        Kind::LUDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(LUDecomposition {}),
        )),
        Kind::LDLDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(LDLDecomposition {}),
        )),
        Kind::RankDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(RankDecomposition {}),
        )),
        Kind::QRDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(QRDecomposition {}),
        )),
        Kind::CholeskyDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(CholeskyDecomposition {}),
        )),
        Kind::SmithDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(SmithDecomposition {}),
        )),
        Kind::HermiteDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(HermiteDecomposition {}),
        )),
        Kind::HessenbergDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(HessenbergDecomposition {}),
        )),
        Kind::SchurDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(SchurDecomposition {}),
        )),
        Kind::PolarDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(PolarDecomposition {}),
        )),
        Kind::SVDDecomposition => any(Py::new(
            py,
            base.add_subclass(MatrixDecomposition {})
                .add_subclass(SVDDecomposition {}),
        )),
        Kind::Matrix => any(Py::new(py, base.add_subclass(Matrix {}))),
        Kind::Solution => any(Py::new(py, base.add_subclass(Solution {}))),
        Kind::OffsetScale => any(Py::new(py, base.add_subclass(OffsetScale {}))),
    }
}

fn any<T>(object: PyResult<Py<T>>) -> PyResult<Py<PyAny>> {
    object.map(Py::into_any)
}

/// The class a value belongs in. Cheap: one node read for most values.
#[inline]
pub(crate) fn kind_of(ctx: &Ctx<'_>, e: Expr) -> Result<Kind, Error> {
    classify(ctx, e, ctx.node_kind(e)?)
}

/// A binder presentation is a call. The common arithmetic heads always
/// select the base wrapper and cannot be binder presentations.
#[inline]
fn classify(ctx: &Ctx<'_>, e: Expr, node: NodeKind) -> Result<Kind, Error> {
    if let NodeKind::Call(head) = node {
        if head == BuiltinFunction::Add.id() || head == BuiltinFunction::Multiply.id() {
            return Ok(Kind::Expression);
        }
        if let Some((value, _)) = verin::binder::names(ctx, e)? {
            return class_of(ctx, value, ctx.node_kind(value)?);
        }
    }
    class_of(ctx, e, node)
}

/// The class of `e`, whose node is of kind `node`.
#[inline]
fn class_of(ctx: &Ctx<'_>, e: Expr, node: NodeKind) -> Result<Kind, Error> {
    Ok(match node {
        NodeKind::Call(function) if Some(function) == unit_function() => unit_kind(ctx, e)?,
        NodeKind::Call(function) if Some(function) == numeric_float() => Kind::Float,
        NodeKind::Call(function) if Some(function) == numeric_approximation() => {
            Kind::Approximation
        }
        NodeKind::Call(function) if Some(function) == no_limit_head() => Kind::NoLimit,
        NodeKind::Call(function) if Some(function) == rule_head() => Kind::Rule,
        NodeKind::Call(function) if Some(function) == sequence_pattern_head() => {
            Kind::SequencePatternVariable
        }
        NodeKind::Call(function)
            if ctx
                .registry()
                .property_key("unevaluated_operation")
                .is_some_and(|key| {
                    matches!(
                        ctx.property(function, key),
                        Some(verin::PropertyValue::Text(_))
                    )
                }) =>
        {
            Kind::Expression
        }
        NodeKind::Call(function) => match ctx
            .registry()
            .function_descriptor(function)
            .map(|d| d.name.as_str())
        {
            Some(
                "matrix_in_ring" | "matrix_add" | "matrix_multiply" | "matrix_exp" | "matrix_power"
                | "inverse" | "transpose" | "linear_solve",
            ) => Kind::Matrix,
            Some("Vector" | "coordinate_vector") => Kind::Vector,
            Some("Covector" | "coordinate_covector") => Kind::Covector,
            Some("Point") => Kind::Point,
            Some("frame_world" | "frame_child") => Kind::Frame,
            Some("parametric_curve") => Kind::Curve,
            Some(
                "coordinates_cartesian"
                | "coordinates_polar"
                | "coordinates_cylindrical"
                | "coordinates_spherical",
            ) => Kind::Coordinates,
            Some(
                "rotation_axis_angle"
                | "rotation_identity"
                | "rotation_inverse"
                | "rotation_matrix"
                | "rotation_planar"
                | "rotation_product"
                | "rotation_quaternion",
            ) => Kind::Rotation,
            Some("rigid_transform") => Kind::RigidTransform,
            Some("affine_transform" | "reflection_normal") => Kind::AffineTransform,
            Some("math_sequence" | "eigenspace_cases") => Kind::MathSequence,
            Some("row_reduction" | "row_reduction_cases") => Kind::RowReduction,
            Some("subspace" | "row_subspace" | "column_subspace" | "subspace_cases") => {
                Kind::Subspace
            }
            Some("eigenspace") => Kind::Eigenspace,
            Some(
                "eigen_decomposition"
                | "eigen_decomposition_cases"
                | "eigen_decomposition_deferred",
            ) => Kind::EigenDecomposition,
            Some(
                "jordan_decomposition"
                | "jordan_decomposition_cases"
                | "jordan_decomposition_deferred",
            ) => Kind::JordanDecomposition,
            Some(
                "lu_decomposition"
                | "pluq_decomposition"
                | "lu_decomposition_cases"
                | "lu_decomposition_deferred",
            ) => Kind::LUDecomposition,
            Some(
                "ldl_decomposition"
                | "pldl_decomposition"
                | "ldl_decomposition_cases"
                | "ldl_decomposition_deferred",
            ) => Kind::LDLDecomposition,
            Some(
                "rank_decomposition" | "rank_decomposition_cases" | "rank_decomposition_deferred",
            ) => Kind::RankDecomposition,
            Some(
                "qr_decomposition"
                | "qrp_decomposition"
                | "qr_decomposition_cases"
                | "qr_decomposition_deferred",
            ) => Kind::QRDecomposition,
            Some(
                "cholesky_decomposition"
                | "p_cholesky_decomposition"
                | "cholesky_decomposition_cases"
                | "cholesky_decomposition_deferred",
            ) => Kind::CholeskyDecomposition,
            Some(
                "smith_decomposition"
                | "smith_decomposition_cases"
                | "smith_decomposition_deferred",
            ) => Kind::SmithDecomposition,
            Some(
                "hermite_decomposition"
                | "hermite_decomposition_cases"
                | "hermite_decomposition_deferred",
            ) => Kind::HermiteDecomposition,
            Some(
                "hessenberg_decomposition"
                | "hessenberg_decomposition_cases"
                | "hessenberg_decomposition_deferred",
            ) => Kind::HessenbergDecomposition,
            Some(
                "schur_decomposition"
                | "schur_decomposition_cases"
                | "schur_decomposition_deferred",
            ) => Kind::SchurDecomposition,
            Some(
                "polar_decomposition"
                | "left_polar_decomposition"
                | "polar_decomposition_cases"
                | "polar_decomposition_deferred",
            ) => Kind::PolarDecomposition,
            Some(
                "svd_decomposition" | "svd_decomposition_cases" | "svd_decomposition_deferred",
            ) => Kind::SVDDecomposition,
            Some("truncated_series") => Kind::SeriesExpansion,
            Some("PolynomialRing") => Kind::PolynomialRing,
            Some("Indeterminate") => Kind::Indeterminate,
            Some("ring_element" | "ring_partial") => Kind::RingElement,
            Some("FiniteField" | "Rationals" | "Reals" | "Complexes") => Kind::Field,
            Some("Integers") => Kind::Ring,
            Some("pi" | "E") => Kind::NamedConstant,
            _ if function == BuiltinFunction::Power.id() && verin::is_imaginary_unit(ctx, e)? => {
                Kind::NamedConstant
            }
            _ => call_kind(function),
        },
        NodeKind::Integer => Kind::Integer,
        NodeKind::Rational => Kind::Rational,
        NodeKind::Symbol => symbol_kind(ctx, e)?,
        NodeKind::Function | NodeKind::Lambda => Kind::Function,
        NodeKind::Operator => Kind::Operator,
        NodeKind::Apply => Kind::FunctionCall,
        NodeKind::Guarded => return guarded_kind(ctx, e),
        NodeKind::Slot => Kind::Expression,
        NodeKind::Pending => return pending_kind(ctx, e),
    })
}

fn pending_kind(ctx: &Ctx<'_>, e: Expr) -> Result<Kind, Error> {
    if ctx.facts(e)?.domain.shape.is_some() {
        return Ok(Kind::LazyMatrix);
    }
    let name = |id| ctx.registry().operation_name(id);
    let mut operation = ctx.pending_operation(e)?;
    // Only the budget adapter can hide the real operation. In the usual
    // case the operation stored on the node already determines the class.
    if operation.map(name) == Some(verin::BUDGETED_PENDING_OPERATION) {
        operation = ctx.pending_operation(verin::pending_budget_source(ctx, e)?)?;
    }
    Ok(operation
        .map(name)
        .and_then(verin::operation_signature)
        .map_or(Kind::LazyExpression, |s| pending_class(s.pending_class)))
}

fn pending_class(class: verin::PendingClass) -> Kind {
    match class {
        verin::PendingClass::Matrix => Kind::LazyMatrix,
        verin::PendingClass::Solution => Kind::LazySolution,
        verin::PendingClass::SeriesExpansion => Kind::LazySeriesExpansion,
        verin::PendingClass::MathSequence => Kind::MathSequence,
        verin::PendingClass::Subspace => Kind::LazySubspace,
        verin::PendingClass::RowReduction => Kind::LazyRowReduction,
        verin::PendingClass::Expression => Kind::LazyExpression,
    }
}

/// A declared function (a symbol in a `Functions` set) is a `Function`.
#[inline]
fn symbol_kind(ctx: &Ctx<'_>, e: Expr) -> Result<Kind, Error> {
    let Some(set) = ctx.facts(e)?.domain.custom else {
        return Ok(Kind::Symbol);
    };
    Ok(match ctx.node_kind(set)? {
        NodeKind::Call(function) if Some(function) == function_space() => Kind::Function,
        _ => Kind::Symbol,
    })
}

fn numeric_float() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function(verin::FLOAT))
}

fn numeric_approximation() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function(verin::APPROXIMATION))
}

fn no_limit_head() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function("no_limit"))
}

fn sequence_pattern_head() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function("sequence_pattern_variable"))
}

fn rule_head() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function("rule"))
}

fn unit_function() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function("Unit"))
}

#[cold]
fn unit_kind(ctx: &Ctx<'_>, e: Expr) -> Result<Kind, Error> {
    Ok(if verin_units::is_offset_scale(ctx, e)? {
        Kind::OffsetScale
    } else {
        Kind::Expression
    })
}

fn function_space() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function("Functions"))
}

fn derivative_head() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function("derivative_of"))
}

/// A guarded value takes the class of the value it guards.
#[cold]
#[inline(never)]
fn guarded_kind(ctx: &Ctx<'_>, e: Expr) -> Result<Kind, Error> {
    match ctx.view(e)? {
        NodeView::Guarded { value, .. } => kind_of(ctx, value),
        _ => Ok(Kind::Expression),
    }
}

const CONDITIONS: [BuiltinFunction; 15] = [
    BuiltinFunction::Equal,
    BuiltinFunction::NotEqual,
    BuiltinFunction::Less,
    BuiltinFunction::LessOrEqual,
    BuiltinFunction::Greater,
    BuiltinFunction::GreaterOrEqual,
    BuiltinFunction::Element,
    BuiltinFunction::And,
    BuiltinFunction::Or,
    BuiltinFunction::Not,
    BuiltinFunction::Implies,
    BuiltinFunction::ForAll,
    BuiltinFunction::Exists,
    BuiltinFunction::True,
    BuiltinFunction::False,
];

/// The functions whose calls are sets, by registered name.
const SETS: &[(&str, Kind)] = &[
    ("Functions", Kind::SetExpression),
    ("EuclideanSpace", Kind::SetExpression),
    ("UnitVectors", Kind::SetExpression),
    ("Naturals", Kind::SetExpression),
    ("Integers", Kind::SetExpression),
    ("Rationals", Kind::SetExpression),
    ("Reals", Kind::SetExpression),
    ("Complexes", Kind::SetExpression),
    ("ExtendedReals", Kind::SetExpression),
    ("ExtendedComplexes", Kind::SetExpression),
    ("PositiveReals", Kind::SetExpression),
    ("NonnegativeReals", Kind::SetExpression),
    ("NegativeReals", Kind::SetExpression),
    ("NonpositiveReals", Kind::SetExpression),
    ("Interval", Kind::Interval),
    ("FiniteSet", Kind::FiniteSet),
    ("union", Kind::SetExpression),
    ("intersection", Kind::SetExpression),
    ("difference", Kind::SetExpression),
    ("ImageSet", Kind::ImageSet),
];

fn set_functions() -> &'static [(FunctionId, Kind)] {
    static IDS: OnceLock<Vec<(FunctionId, Kind)>> = OnceLock::new();
    IDS.get_or_init(|| {
        let registry = verin::registry();
        SETS.iter()
            .filter_map(|(name, class)| registry.function(name).map(|id| (id, *class)))
            .collect()
    })
}

fn solution_function() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function("solution"))
}

fn matrix_function() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function("matrix"))
}

fn symmetric_matrix_function() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function("symmetric_matrix"))
}

fn complex_interval_function() -> Option<FunctionId> {
    static ID: OnceLock<Option<FunctionId>> = OnceLock::new();
    *ID.get_or_init(|| verin::registry().function(verin::COMPLEX_INTERVAL))
}

#[inline]
fn call_kind(function: FunctionId) -> Kind {
    if function == BuiltinFunction::Add.id()
        || function == BuiltinFunction::Multiply.id()
        || function == BuiltinFunction::Power.id()
    {
        Kind::Expression
    } else if function == BuiltinFunction::Infinity.id()
        || function == BuiltinFunction::NegativeInfinity.id()
        || function == BuiltinFunction::ComplexInfinity.id()
    {
        Kind::InfiniteValue
    } else if CONDITIONS.iter().any(|f| f.id() == function) {
        Kind::Condition
    } else if let Some((_, kind)) = set_functions().iter().find(|(id, _)| *id == function) {
        *kind
    } else if Some(function) == complex_interval_function() {
        Kind::ComplexInterval
    } else if Some(function) == matrix_function() || Some(function) == symmetric_matrix_function() {
        Kind::Matrix
    } else if Some(function) == solution_function() {
        Kind::Solution
    } else if Some(function) == derivative_head() {
        // `derivative_of(f, 1)` is a function value: `f′`.
        Kind::Function
    } else {
        Kind::FunctionCall
    }
}
