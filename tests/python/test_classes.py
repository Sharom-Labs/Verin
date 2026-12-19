"""The Python class tree: each value is wrapped in the class for its node,
and generated methods attach to the right classes."""

import pytest

from verin import (
    Condition,
    Expression,
    Function,
    FunctionCall,
    Integer,
    NamedConstant,
    Number,
    Rational,
    Reals,
    SetExpression,
    Symbol,
    E,
    I,
    pi,
)

x = Symbol("x")


@pytest.mark.parametrize(
    ("value", "cls"),
    [
        (x, Symbol),
        (Integer(3), Integer),
        (x - x + 2, Integer),
        (Rational(1, 2), Rational),
        (Rational(4, 2), Integer),
        (x + 1, Expression),
        (x < 1, Condition),
        (Reals, SetExpression),
        (x / x, Integer),
    ],
    ids=repr,
)
def test_values_get_the_class_of_their_node(value, cls):
    assert type(value) is cls
    assert isinstance(value, Expression)


def test_numbers_share_a_base_class():
    assert isinstance(Integer(1), Number)
    assert isinstance(Rational(1, 3), Number)
    assert not isinstance(x, Number)


def test_every_class_derives_from_expression():
    for cls in (Number, Integer, Rational, Symbol, Function, FunctionCall, Condition, SetExpression):
        assert issubclass(cls, Expression)


def test_abstract_classes_cannot_be_called():
    with pytest.raises(TypeError):
        Expression()
    with pytest.raises(TypeError):
        Condition()


def test_condition_methods_live_on_conditions_only():
    assert hasattr(x < 1, "implies")
    assert not hasattr(x, "implies")


def test_expression_methods_reach_every_class():
    assert (x < 1).simplify() == (x < 1)
    assert Integer(2).equal_to(2) == Integer(2).equal_to(Integer(2))


def test_constructors_are_the_classes():
    assert Symbol("x") is not x
    assert Symbol("x") == x
    assert Integer(2**80) == Integer(2**80)


@pytest.mark.parametrize(("text", "constant"), [("pi", pi), ("E", E), ("(-1)^(1/2)", I)])
def test_named_numbers_keep_their_type_when_reconstructed(text, constant):
    rebuilt = Expression.parse(text)
    assert rebuilt == constant
    assert isinstance(rebuilt, NamedConstant)
    assert isinstance(constant, NamedConstant)
    assert isinstance(constant, Number)
    assert not isinstance(Symbol("ordinary_scalar"), NamedConstant)
