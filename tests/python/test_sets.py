"""The standard sets and `Interval` as Python values, and symbol domains."""

import pytest

import cedar
from cedar import (
    Condition,
    Interval,
    NameConflict,
    PositiveReals,
    Rational,
    Reals,
    SetExpression,
    Symbol,
)

STANDARD = [
    "Naturals",
    "Integers",
    "Rationals",
    "Reals",
    "Complexes",
    "ExtendedReals",
    "ExtendedComplexes",
    "PositiveReals",
    "NonnegativeReals",
    "NegativeReals",
    "NonpositiveReals",
]


@pytest.mark.parametrize("name", STANDARD)
def test_each_standard_set_is_a_set_value_that_round_trips(name):
    value = getattr(cedar, name)
    assert isinstance(value, SetExpression)
    assert eval(repr(value), {name: value}) == value


def test_intervals_take_bools_or_condition_constants():
    closed = Interval(0, 1)
    assert isinstance(closed, SetExpression)
    assert Interval(0, 1, False, True) == Interval(0, 1, right_open=True)
    assert Interval(0, 1, Condition.false, Condition.true) == Interval(0, 1, right_open=True)
    with pytest.raises(TypeError):
        Interval(0, 1, left_open=1)


def test_a_positive_symbol_drops_the_guard_on_a_root_of_its_square():
    p = Symbol("p", domain=PositiveReals)
    assert (p**2) ** Rational(1, 2) == p


def test_a_symbol_in_an_interval_with_a_positive_start_is_positive():
    u = Symbol("u", domain=Interval(1, 2))
    assert (u**2) ** Rational(1, 2) == u


def test_redefining_a_symbol_with_another_domain_raises():
    Symbol("r", domain=Reals)
    with pytest.raises(NameConflict):
        Symbol("r", domain=PositiveReals)
