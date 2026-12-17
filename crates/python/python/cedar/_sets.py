"""The standard sets, ``Interval``, and ``Functions``, as values.

The sets have no symbols, so they mean the same in every workspace: using
one inside ``with Workspace():`` copies it in.
"""

from cedar import _cedar
from cedar._cedar import Condition, Expression, SetExpression

Naturals: SetExpression = _cedar.construct("Naturals")
"""The natural numbers ℕ, including 0 (as in Lean)."""
Integers: SetExpression = _cedar.construct("Integers")
Rationals: SetExpression = _cedar.construct("Rationals")
Reals: SetExpression = _cedar.construct("Reals")
Complexes: SetExpression = _cedar.construct("Complexes")
"""The finite complex numbers: the default domain of a symbol."""
ExtendedReals: SetExpression = _cedar.construct("ExtendedReals")
"""The reals with the two infinities (Lean's ``EReal``)."""
ExtendedComplexes: SetExpression = _cedar.construct("ExtendedComplexes")
PositiveReals: SetExpression = _cedar.construct("PositiveReals")
NonnegativeReals: SetExpression = _cedar.construct("NonnegativeReals")
NegativeReals: SetExpression = _cedar.construct("NegativeReals")
NonpositiveReals: SetExpression = _cedar.construct("NonpositiveReals")


def _flag(value: "bool | Condition", parameter: str) -> Condition:
    if value is True:
        return Condition.true
    if value is False:
        return Condition.false
    if isinstance(value, Condition):
        return value
    raise TypeError(f"{parameter} must be True or False, not {type(value).__name__}")


def Interval(
    start: "Expression | int",
    end: "Expression | int",
    left_open: "bool | Condition" = False,
    right_open: "bool | Condition" = False,
) -> SetExpression:
    """The real interval from ``start`` to ``end``, closed unless an end is
    open. Empty (not an error) when ``start > end``, as in Lean."""
    return _cedar.construct(
        "Interval", start, end, _flag(left_open, "left_open"), _flag(right_open, "right_open")
    )


def Functions(codomain: SetExpression = Complexes, arity: "int | None" = None) -> SetExpression:
    """The functions of ``arity`` arguments (any number for ``None``) with
    values in ``codomain``: the domain of a ``Function("f")``."""
    any_arity = _cedar.construct("tuple")
    return _cedar.construct("Functions", codomain, any_arity if arity is None else arity)


__all__ = [
    "Complexes",
    "Functions",
    "ExtendedComplexes",
    "ExtendedReals",
    "Integers",
    "Interval",
    "Naturals",
    "NegativeReals",
    "NonnegativeReals",
    "NonpositiveReals",
    "PositiveReals",
    "Rationals",
    "Reals",
]
