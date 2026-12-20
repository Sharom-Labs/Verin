"""The standard sets and `Interval` as Python values, and symbol domains."""

import pytest

import verin
from verin import (
    Condition,
    Expression,
    FiniteSet,
    ImageSet,
    Integer,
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
    value = getattr(verin, name)
    assert isinstance(value, SetExpression)
    assert eval(repr(value), {name: value}) == value


def test_intervals_take_bools_or_condition_constants():
    closed = Interval(0, 1)
    assert isinstance(closed, Interval) and issubclass(Interval, SetExpression)
    assert isinstance(Expression.parse("Interval(0, 1, false, false)"), Interval)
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


@pytest.mark.parametrize("members", [(), (-3, 5), (2, 2, 3)])
def test_exact_finite_set_membership_agrees_with_concrete_members(members):
    values = verin.Expression.parse(f"FiniteSet({', '.join(map(str, members))})")
    for value in range(-4, 7):
        assert verin.Integer(value).element_of(values).always() is (value in members)


def test_finite_set_membership_does_not_guess_symbolic_equality():
    x = Symbol("finite_member")
    finite = verin.Expression.parse("FiniteSet(1, finite_member)")
    assert x.element_of(finite).always() is True
    assert verin.Integer(2).element_of(finite).always() is verin.Unknown


@pytest.mark.parametrize("members", [(), (0,), (1, -1, 1)])
def test_finite_sets_are_typed_on_construction_and_parsing(members):
    finite = FiniteSet(*members)
    assert isinstance(finite, FiniteSet) and issubclass(FiniteSet, SetExpression)
    assert isinstance(Expression.parse(str(finite)), FiniteSet)


@pytest.mark.parametrize("method, op", [
    ("union", set.union), ("intersection", set.intersection), ("difference", set.difference),
])
@pytest.mark.parametrize("bits", range(8))
def test_finite_set_algebra_has_the_expected_members(method, op, bits):
    universe = (-1, 0, 1)
    left = {n for i, n in enumerate(universe) if bits & (1 << i)}
    right = {n for i, n in enumerate(universe) if ((bits + 3) % 8) & (1 << i)}
    result = getattr(FiniteSet(*sorted(left)), method)(FiniteSet(*sorted(right)))
    assert isinstance(result, FiniteSet)
    expected = op(left, right)
    for n in (*universe, 2):
        assert Integer(n).element_of(result).always() is (n in expected)


@pytest.mark.parametrize("method, expected", [
    ("union", (True, True, True, False)),
    ("intersection", (False, True, False, False)),
    ("difference", (True, False, False, False)),
])
def test_held_set_algebra_has_lowercase_heads_and_decidable_membership(method, expected):
    a, b = Interval(0, 1), Interval(1, 2)
    result = getattr(a, method)(b)
    assert isinstance(result, SetExpression)
    assert str(result).startswith(method + "(")
    assert Expression.parse(str(result)) == result
    assert tuple(Integer(n).element_of(result).always() for n in range(4)) == expected


def test_set_algebra_is_not_operator_overloaded():
    import operator

    for op in (operator.or_, operator.and_, operator.sub):
        with pytest.raises(TypeError):
            op(FiniteSet(1), Interval(0, 1))


def test_image_set_constructs_and_round_trips_a_restricted_tuple_image():
    t = Symbol("image_parameter", domain=Reals)
    image = ImageSet((t, 1 / t), t, where=t.not_equal_to(0))
    assert isinstance(image, ImageSet) and issubclass(ImageSet, SetExpression)
    assert "where=" in str(image)
    assert Expression.parse(str(image)) == image
    assert eval(repr(image), dict(vars(verin), image_parameter=t)) == image
    assert ImageSet(t, t) != ImageSet(t, t, where=t.greater_than(0))
    with pytest.raises(verin.InvalidArgument, match="parameters"):
        ImageSet(t, 0, where=t.not_equal_to(0))
    with pytest.raises(verin.InvalidArgument, match="condition"):
        ImageSet(t, t, where=t)
