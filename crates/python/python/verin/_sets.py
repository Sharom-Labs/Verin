"""The standard sets, ``Interval``, and ``Functions``, as values.

The sets have no symbols, so they mean the same in every workspace: using
one inside ``with Workspace():`` copies it in.
"""

from verin import _verin
from verin._verin import Condition, Expression, FiniteSet, Interval, SetExpression

Naturals: SetExpression = _verin.construct("Naturals")
"""The natural numbers ℕ, including 0 (as in Lean)."""
Integers: SetExpression = _verin.construct("Integers")
Rationals: SetExpression = _verin.construct("Rationals")
Reals: SetExpression = _verin.construct("Reals")
Complexes: SetExpression = _verin.construct("Complexes")
"""The finite complex numbers: the default domain of a symbol."""
ExtendedReals: SetExpression = _verin.construct("ExtendedReals")
"""The reals with the two infinities (Lean's ``EReal``)."""
ExtendedComplexes: SetExpression = _verin.construct("ExtendedComplexes")
PositiveReals: SetExpression = _verin.construct("PositiveReals")
NonnegativeReals: SetExpression = _verin.construct("NonnegativeReals")
NegativeReals: SetExpression = _verin.construct("NegativeReals")
NonpositiveReals: SetExpression = _verin.construct("NonpositiveReals")


def _power(self, exponent):
    if isinstance(exponent, tuple):
        exponent = _verin.construct("tuple", *exponent)
    return Expression.__pow__(self, exponent)


SetExpression.__pow__ = _power


def _flag(value: "bool | Condition", parameter: str) -> bool:
    if value is True or isinstance(value, Condition) and value == Condition.true:
        return True
    if value is False or isinstance(value, Condition) and value == Condition.false:
        return False
    raise TypeError(f"{parameter} must be True or False, not {type(value).__name__}")


_interval_new = Interval.__new__


def _interval(
    cls: type,
    start: "Expression | int",
    end: "Expression | int",
    left_open: "bool | Condition" = False,
    right_open: "bool | Condition" = False,
    *,
    budget=None,
) -> Interval:
    """The real interval from ``start`` to ``end``, closed by default."""
    return _interval_new(
        cls, start, end, _flag(left_open, "left_open"), _flag(right_open, "right_open"), budget=budget
    )


Interval.__new__ = staticmethod(_interval)


def Functions(codomain: SetExpression = Complexes, arity: "int | None" = None) -> SetExpression:
    """The functions of ``arity`` arguments (any number for ``None``) with
    values in ``codomain``: the domain of a ``Function("f")``."""
    any_arity = _verin.construct("tuple")
    return _verin.construct("Functions", codomain, any_arity if arity is None else arity)


__all__ = [
    "Complexes",
    "Functions",
    "FiniteSet",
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
