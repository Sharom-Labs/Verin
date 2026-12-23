"""Verin: a computer algebra system.

```python
from verin import Symbol
x = Symbol("x")
(x / x).print()  # 1  (x ≠ 0)
```
"""

from dataclasses import dataclass
from typing import TYPE_CHECKING as _TYPE_CHECKING

from verin import _verin
from verin._characters import Character
from verin._incomplete import Attempt
from verin._verin import (
    Approximation,
    ComplexInterval,
    NoLimit,
    Rule,
    SequencePatternVariable,
    Condition,
    Float,
    Expression,
    Function,
    FunctionCall,
    InfiniteValue,
    Interval,
    FiniteSet,
    ImageSet,
    Integer,
    MathSequence,
    Eigenspace,
    Subspace,
    RowReduction,
    MatrixDecomposition,
    EigenDecomposition,
    JordanDecomposition,
    HessenbergDecomposition,
    SchurDecomposition,
    PolarDecomposition,
    SVDDecomposition,
    SmithDecomposition,
    HermiteDecomposition,
    RankDecomposition,
    QRDecomposition,
    CholeskyDecomposition,
    LUDecomposition,
    LDLDecomposition,
    Matrix,
    Vector,
    Covector,
    Point,
    Frame,
    Coordinates,
    Curve,
    Rotation,
    RigidTransform,
    Transform,
    AffineTransform,
    PolynomialRing,
    Indeterminate,
    _RingElement,
    NamedConstant,
    Number,
    Operator,
    Rational,
    SetExpression,
    SeriesExpansion,
    Settings,
    Solution,
    Symbol,
    Workspace,
    settings,
    _OffsetScale,
)
from abc import ABC as _ABC, ABCMeta as _ABCMeta


class _AlgebraicRole(_ABCMeta):
    # Standard sets retain their concrete SetExpression type.
    def __instancecheck__(cls, value):
        return isinstance(value, SetExpression) and (
            value._is_field if cls is Field else value._is_ring
        )


class Ring(SetExpression, metaclass=_AlgebraicRole):
    """A set equipped with its ring operations."""


class Field(Ring):
    """A ring in which every nonzero element is invertible."""


Ring.register(PolynomialRing)


from verin._operations import (
    APPROXIMATION_METHODS, COMPLEXINTERVAL_METHODS, CONDITION_METHODS, EXPRESSION_METHODS, FLOAT_METHODS,
    OPERATOR_METHODS, OFFSETSCALE_METHODS, NOLIMIT_METHODS, RULE_METHODS,
)
from verin import errors as _errors
from verin.errors import *  # noqa: F403
from verin._operations._services import RecordingMethods, WorkspaceMethods
from verin._predicates import Unknown
from verin._lazy import LazyExpression
from verin import _interrupts
from verin._reports import Evidence, Report, Step

_interrupts.install()


def _mix_in(target: type, mixins: tuple[type, ...], *, constructors=True, override_inherited=False) -> None:
    """Copies the generated methods onto the native class.

    The native class cannot have Python base classes, and native fast paths
    create its instances directly, so the generated mixins are applied by
    copying their attributes. A name defined natively is never replaced.
    """
    for mixin in mixins:
        for name, value in vars(mixin).items():
            if name == "__new__":
                if constructors:
                    setattr(target, name, staticmethod(value))
                continue
            if (name.startswith("__") and name not in {"__getitem__", "__call__"}) or (
                name in vars(target) or (not override_inherited and hasattr(target, name))
            ):
                continue
            setattr(target, name, value)


from verin._incomplete import _expression_html, _expression_markdown

_mix_in(Workspace, (WorkspaceMethods,))
_mix_in(_verin._Recording, (RecordingMethods,))
_mix_in(Expression, EXPRESSION_METHODS)
Expression._repr_html_ = _expression_html
Expression._repr_markdown_ = _expression_markdown
_mix_in(Condition, CONDITION_METHODS)
_mix_in(Float, FLOAT_METHODS)
_mix_in(Approximation, APPROXIMATION_METHODS)
_mix_in(ComplexInterval, COMPLEXINTERVAL_METHODS)
_mix_in(NoLimit, NOLIMIT_METHODS)
from verin._operations.calculus import COORDINATES_METHODS, CURVE_METHODS, SERIESEXPANSION_METHODS, VECTOR_METHODS as CHART_VECTOR_METHODS

from verin._operations.linear_algebra import (
    AFFINETRANSFORM_METHODS, FRAME_METHODS, POINT_METHODS, RIGIDTRANSFORM_METHODS,
    ROTATION_METHODS, SCALING_METHODS, VECTOR_METHODS, Reflection,
)

class Scaling(*SCALING_METHODS):
    """Constructs an affine scaling, with an identity returned as a Rotation."""


_mix_in(Frame, FRAME_METHODS)
_mix_in(Coordinates, COORDINATES_METHODS)
_mix_in(Curve, CURVE_METHODS)
_mix_in(AffineTransform, AFFINETRANSFORM_METHODS, override_inherited=True)
_mix_in(Rotation, ROTATION_METHODS, override_inherited=True)
_mix_in(RigidTransform, RIGIDTRANSFORM_METHODS, override_inherited=True)
from verin._transform_protocol import install as _install_transform_protocol
_install_transform_protocol(Transform, RigidTransform)
_mix_in(Point, POINT_METHODS)
_mix_in(Vector, VECTOR_METHODS + CHART_VECTOR_METHODS)
from verin._coordinates import _install_coordinates
_install_coordinates(Coordinates, Vector, Expression)
Covector.components = Vector.components
Covector.in_coordinates = Vector.in_coordinates
Covector.dot = Vector.dot
Covector.normalize = Vector.normalize
# Declared geometric dimensions belong to symbols, not to a separate class.
_mix_in(Symbol, VECTOR_METHODS + POINT_METHODS, constructors=False)
_mix_in(SeriesExpansion, SERIESEXPANSION_METHODS)
SeriesExpansion.__add__ = SeriesExpansion.__radd__ = SeriesExpansion.series_add
SeriesExpansion.__mul__ = SeriesExpansion.__rmul__ = SeriesExpansion.series_multiply
from verin._operations.linear_algebra import (
    EIGENDECOMPOSITION_METHODS,
    EIGENSPACE_METHODS,
    MATHSEQUENCE_METHODS,
    MATRIX_METHODS,
    SUBSPACE_METHODS,
)
from verin._spectral import install as _install_spectral, _install_decomposition

_mix_in(Matrix, MATRIX_METHODS)
_mix_in(MathSequence, MATHSEQUENCE_METHODS)
_mix_in(Subspace, SUBSPACE_METHODS)
_mix_in(Eigenspace, EIGENSPACE_METHODS)
_mix_in(EigenDecomposition, EIGENDECOMPOSITION_METHODS)
_install_spectral(MathSequence, Subspace, RowReduction, MatrixDecomposition, EigenDecomposition, JordanDecomposition)
_install_decomposition(LUDecomposition, "lu", "PLUQ", optional="Q", aliases={
    "permutation": "P", "lower": "L", "upper": "U",
})
_install_decomposition(LDLDecomposition, "ldl", "PLD", optional="P")
_install_decomposition(RankDecomposition, 'rank', 'CF')
_install_decomposition(QRDecomposition, 'qr', 'QRP', optional='P', aliases={'orthogonal': 'Q', 'upper': 'R'})
_install_decomposition(CholeskyDecomposition, 'cholesky', 'PL', optional='P')
_install_decomposition(SmithDecomposition, 'smith', 'USV')
_install_decomposition(HermiteDecomposition, 'hermite', 'UH')
_install_decomposition(HessenbergDecomposition, 'hessenberg', 'QH')
_install_decomposition(SchurDecomposition, 'schur', 'QT')
_install_decomposition(PolarDecomposition, 'polar', 'UP')
_install_decomposition(SVDDecomposition, 'svd', 'USV')
_mix_in(Rule, RULE_METHODS)
from verin._operations.rewriting import FUNCTION_METHODS, SEQUENCEPATTERNVARIABLE_METHODS

_mix_in(Function, FUNCTION_METHODS)
_mix_in(SequencePatternVariable, SEQUENCEPATTERNVARIABLE_METHODS)
from verin._operations.sets import FINITESET_METHODS, IMAGESET_METHODS, INTERVAL_METHODS, SETEXPRESSION_METHODS

_mix_in(SetExpression, SETEXPRESSION_METHODS)
_mix_in(Interval, INTERVAL_METHODS)
_mix_in(FiniteSet, FINITESET_METHODS)
_mix_in(ImageSet, IMAGESET_METHODS)
_mix_in(Operator, OPERATOR_METHODS)
_mix_in(_OffsetScale, OFFSETSCALE_METHODS)

# Generated free functions and mathematical constants are exported at the top level.
from verin import _operations  # noqa: E402

if _TYPE_CHECKING:
    from verin._operations import *  # noqa: F403

_FREE_EXPORTS = [
    name
    for module in vars(_operations).values()
    if isinstance(module, type(_operations))
    for name in getattr(module, "__all__", ())
    if not name.endswith("Methods")
]
globals().update({name: getattr(_operations, name) for name in _FREE_EXPORTS})

from verin import number_theory as number_theory  # noqa: E402

from verin import special as special  # noqa: E402


def _rational(cls: type, numerator: int, denominator: int, *, budget=None) -> Expression:
    return _verin.rational(numerator, denominator, budget=budget)


# `Rational(4, 2)` is the Integer 2, so its constructor is set here: a
# native constructor must return its own class.
Rational.__new__ = staticmethod(_rational)  # type: ignore[method-assign]
Rational.__new__.__doc__ = _verin.rational.__doc__

Condition.true = _verin.construct("true")  # type: ignore[attr-defined]
infinity: InfiniteValue = _verin.construct("infinity")
"""`+∞`, the extended reals' top (Lean's `EReal` `⊤`); `-infinity` is `-∞`."""
complex_infinity: InfiniteValue = _verin.construct("complex_infinity")
"""The one unsigned point at infinity of the extended complex plane."""
Condition.false = _verin.construct("false")  # type: ignore[attr-defined]

from verin import _storage  # noqa: E402
from verin._storage import (  # noqa: E402
    CacheStatus,
    SavedWork,
    SaveReport,
    cache_status,
    load,
    save,
    use_cache,
)

Workspace.save = _storage._workspace_save  # type: ignore[attr-defined]


def derivative_of(function: Function, position: int) -> Function:
    """The partial derivative of ``function`` along its argument at
    ``position``, counted from 1: ``derivative_of(q, 1)(t)`` is ``q′(t)``,
    ``derivative_of(f, 2)(x, y)`` is ``∂₂f(x, y)``. Derivatives of calls
    build these heads; this spelling is the code form that reads them back."""
    return _verin.construct("derivative_of", function, position)

from verin._operations import algebra as _algebra
from verin._operations.algebra import finite_field as FiniteField


from weakref import WeakValueDictionary as _WeakValueDictionary


# Preserve the Python owner while it is alive, without retaining its workspace.
_ring_owners = _WeakValueDictionary()


def _owner(ring):
    key = hash(ring)
    previous = _ring_owners.get(key)
    if previous is not None and previous == ring:
        return previous
    _ring_owners[key] = ring
    return ring


def _polynomial_ring(cls, *names, coefficient_domain):
    """Return the ring and its indeterminates, in the given order."""
    if len(names) == 1 and isinstance(names[0], tuple):
        names = names[0]
    ring, *indeterminates = _algebra.polynomial_ring(tuple(names), coefficient_domain)
    return (_owner(ring), *indeterminates)


def _evaluate_polynomial(self, values, *extra):
    from collections.abc import Mapping

    if extra or isinstance(values, (list, tuple)):
        raise TypeError("pass a single mapping, such as p({x: 2, y: 5})")
    if isinstance(values, Mapping):
        # The engine diagnoses foreign keys with the actual ring's names.
        # Unrepresentable Python keys are invalid keys too.
        values = {key if isinstance(key, Expression) else None: value
                  for key, value in values.items()}
    return _algebra._RINGELEMENT_METHODS[0].__call__(self, values)


PolynomialRing.__new__ = staticmethod(_polynomial_ring)
PolynomialRing.__call__ = _algebra.POLYNOMIALRING_METHODS[0].__call__
_RingElement.__call__ = _evaluate_polynomial
_RingElement.ring = property(lambda p: _owner(_algebra._RINGELEMENT_METHODS[0].ring.fget(p)))

from verin import _matrices  # noqa: E402, F401
from verin._piecewise import Piecewise  # noqa: E402
from verin._solutions import Case  # noqa: E402
from verin import _sets  # noqa: E402
from verin._sets import *  # noqa: E402, F403
from verin import units  # noqa: E402


@dataclass(frozen=True)
class Decorations:
    """Accents and side scripts on a symbol: part of its identity, never of
    its meaning. ``over=`` and ``under=`` take one mark or a sequence, stacked
    from the symbol outward."""

    over: str | tuple[str, ...] | None = None
    under: str | tuple[str, ...] | None = None
    left_superscript: str | None = None
    left_subscript: str | None = None
    primes: int = 0


__all__ = [
    "number_theory",

    "special",
    "Attempt",
    "Approximation",
    "ComplexInterval",
    "NoLimit",
    "Rule",
    "Case",
    "Character",
    "Condition",
    "Decorations",
    "Evidence",
    "Expression",
    "Float",
    "Function",
    "FunctionCall",
    "InfiniteValue",
    "Integer",
    "LazyExpression",
    "Unknown",
    "MathSequence",
    "Eigenspace",
    "Subspace",
    "RowReduction",
    "MatrixDecomposition",
    "EigenDecomposition",
    "JordanDecomposition",
    "HessenbergDecomposition",
    "SchurDecomposition",
    "PolarDecomposition",
    "SVDDecomposition",
    "SmithDecomposition",
    "HermiteDecomposition",
    "RankDecomposition",
    "QRDecomposition",
    "CholeskyDecomposition",
    "LUDecomposition",
    "LDLDecomposition",
    "Matrix",
    "Vector",
    "Covector",
    "Point",
    "Frame",
    "Coordinates",
    "Curve",
    "Rotation",
    "RigidTransform",
    "Transform",
    "AffineTransform",
    "Reflection",
    "Scaling",
    "Ring",
    "Field",
    "PolynomialRing",
    "Indeterminate",
    "FiniteField",
    "NamedConstant",
    "Number",
    "Operator",
    "Piecewise",
    "Rational",
    "Report",
    "SetExpression",
    "ImageSet",
    "SeriesExpansion",
    "Settings",
    "Solution",
    "Step",
    "Symbol",
    "Workspace",
    "complex_infinity",
    "derivative_of",
    "infinity",
    "settings",
    "units",
    *_FREE_EXPORTS,
    *_storage.__all__,
    *_sets.__all__,
    *_errors.__all__,
]


def __getattr__(name: str):
    message = f"module {__name__!r} has no attribute {name!r}"
    preferred = _verin._elementary_name_hint(name)
    if preferred is not None:
        message += f"; did you mean {preferred!r}?"
    raise AttributeError(message, name=name)
