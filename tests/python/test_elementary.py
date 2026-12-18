"""Elementary constructors, exact Python inputs, and their printed forms."""

from fractions import Fraction

import pytest

from verin import (
    E, I, Expression, Float, Integer, Rational, Symbol, Undefined, cos, exp, log, pi, sin, sqrt, tan,
)

x = Symbol("x")


@pytest.mark.parametrize(
    "text, printed",
    [
        ("arcsin(1/2)", "π/6"),
        ("arccos(-1/2)", "2·π/3"),
        ("arctan(sqrt(3))", "π/3"),
        ("arctan2(1, -1)", "3·π/4"),
        ("arctan2(x, x)", "arctan2(x, x)"),
        ("cosh(log(2))", "5/4"),
        ("sinh(-x)", "-sinh(x)"),
        ("arcosh(0)", "π·ⅈ/2"),
        ("artanh(-x)", "-artanh(x)"),
        ("sin(arcsin(x))", "x"),
        ("arcsin(sin(x))", "arcsin(sin(x))"),
        ("tan(arctan(x))", "x  (x² + 1 ≠ 0)"),
        ("sec(x)", "1/cos(x)"),
    ],
)
def test_construction_and_printing(text, printed):
    assert str(Expression.parse(text)) == printed


@pytest.mark.parametrize(
    "name", ["arcsin", "arccos", "arctan", "sinh", "cosh", "tanh", "arsinh", "arcosh", "artanh"]
)
def test_round_trip(name):
    e = Expression.parse(f"{name}(x + 1)")
    assert Expression.parse(str(e)) == e


def test_latex():
    assert Expression.parse("arcsin(x)").to_latex() == "\\arcsin\\left(x\\right)"
    assert Expression.parse("arsinh(x)").to_latex() == "\\operatorname{arsinh}\\left(x\\right)"


@pytest.mark.parametrize("text", ["arctan(I)", "artanh(1)", "arctan2(0, 0)"])
def test_poles_are_undefined(text):
    with pytest.raises(Undefined):
        Expression.parse(text)


FUNCTIONS = (exp, log, sin, cos, tan, sqrt)


@pytest.mark.parametrize("function", FUNCTIONS)
@pytest.mark.parametrize("text", ["x", "2*x+1", "-3/2", "2", "1+I"])
def test_callable_and_printed_forms_agree_with_parsing(function, text):
    value = function(Expression.parse(text)).evaluate()
    assert value == Expression.parse(f"{function.__name__}({text})")
    assert Expression.parse(str(value)) == value


@pytest.mark.parametrize("function", FUNCTIONS)
def test_callables_accept_exact_python_operands_but_not_host_floats(function):
    assert function(2).evaluate() == function(Expression.parse("2")).evaluate()
    fraction = Fraction(2**67 + 1, 2**68 + 3)
    exact = Rational(fraction.numerator, fraction.denominator)
    assert function(fraction).evaluate() == function(exact).evaluate()
    assert isinstance(function(Float(0.25, read_as="printed")), Expression)
    with pytest.raises(TypeError, match=r'Float\(value, read_as="printed"\)'):
        function(0.25)


@pytest.mark.parametrize(
    "function, local_derivative, slit",
    [
        (exp, "exp({u})", False),
        (log, "1/({u})", True),
        (sin, "cos({u})", False),
        (cos, "-sin({u})", False),
        (tan, "1+tan({u})^2", False),
        (sqrt, "1/(2*sqrt({u}))", True),
    ],
)
@pytest.mark.parametrize("scale", [1, 2, 5])
def test_registered_derivative_rules_compose(function, local_derivative, slit, scale):
    u = f"{scale}*x+1"
    expected = f"{scale}*({local_derivative.format(u=u)})"
    if slit:
        expected += f"  (¬(({u}) ∈ NonpositiveReals))"
    actual = function(Expression.parse(u)).derivative(x).evaluate()
    assert actual == Expression.parse(expected)


def test_constants_participate_in_exact_construction():
    assert sin(pi / 2) == Integer(1)
    assert log(E) == Integer(1)
    assert sqrt(-1) == I
    assert I**2 == Integer(-1)
