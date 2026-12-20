"""Elementary constructors, exact Python inputs, and their printed forms."""

from fractions import Fraction

import pytest
import verin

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
        ("arctan(x=-1, y=1)", "3·π/4"),
        ("arctan(x=x, y=x)", "arctan(x=x, y=x)"),
        ("arctan(x=1, y=2)", "arctan(x=1, y=2)"),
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


@pytest.mark.parametrize("text", ["arctan(I)", "artanh(1)", "arctan(x=0, y=0)"])
def test_poles_are_undefined(text):
    with pytest.raises(Undefined):
        Expression.parse(text)


FUNCTIONS = (exp, log, sin, cos, tan, sqrt) + tuple(
    getattr(verin, name) for name in (
        "arcsin", "arccos", "arctan", "sinh", "cosh", "tanh", "arsinh", "arcosh", "artanh",
        "sec", "csc", "cot", "sech", "csch", "coth",
    )
)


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
        (verin.sinh, "cosh({u})", False),
        (verin.cosh, "sinh({u})", False),
        (verin.tanh, "1-tanh({u})^2", False),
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


@pytest.mark.parametrize("first, second", [(1, 2), (-3, 5), (-5, -2), (3, -4), ("x", "x+1")])
def test_point_angle_keyword_order_and_round_trip(first, second):
    first = Expression.parse(str(first))
    second = Expression.parse(str(second))
    value = verin.arctan(y=second, x=first)
    assert value == Expression.parse(f"arctan(x={first}, y={second})")
    assert Expression.parse(str(value)) == value
    assert eval(repr(value), {"Expression": Expression, "arctan": verin.arctan, "x": x}) == value


@pytest.mark.parametrize("args, kwargs, source", [
    ((1, 2), {}, "arctan(1, 2)"), ((), {"x": 1}, "arctan(x=1)"),
    ((1,), {"y": 2}, "arctan(1, y=2)"), ((), {"z": 1}, "arctan(z=1)"),
])
def test_point_angle_requires_both_coordinate_keywords(args, kwargs, source):
    with pytest.raises(TypeError, match=r"arctan\(x=…, y=…\)"):
        verin.arctan(*args, **kwargs)
    with pytest.raises(verin.UsageError, match=r"arctan\(x=…, y=…\)"):
        Expression.parse(source)


@pytest.mark.parametrize("foreign, preferred", [
    ("asin", "arcsin"), ("acos", "arccos"), ("atan", "arctan"),
    ("atan2", "arctan(x=…, y=…)"), ("arctan2", "arctan(x=…, y=…)"),
    ("asinh", "arsinh"), ("arcsinh", "arsinh"), ("acosh", "arcosh"),
    ("arccosh", "arcosh"), ("atanh", "artanh"), ("arctanh", "artanh"),
])
def test_foreign_spellings_suggest_the_public_name(foreign, preferred):
    with pytest.raises(AttributeError) as attr:
        getattr(verin, foreign)
    with pytest.raises(verin.UnknownName) as parse:
        Expression.parse(f"{foreign}(x)")
    assert f"did you mean '{preferred}'?" in str(attr.value)
    assert f"did you mean '{preferred}'?" in str(parse.value)


@pytest.mark.parametrize("name, expected", [
    ("sec", "cos(x)^-1"), ("csc", "sin(x)^-1"), ("cot", "cos(x)*sin(x)^-1"),
    ("sech", "cosh(x)^-1"), ("csch", "sinh(x)^-1"), ("coth", "cosh(x)*sinh(x)^-1"),
])
def test_reciprocals_construct_powers(name, expected):
    assert getattr(verin, name)(x) == Expression.parse(expected)


def test_lambert_w_branch_validation_and_exact_values():
    from verin import E, Expression, Integer, Integers, InvalidArgument, Symbol, Undefined, lambert_w

    k = Symbol("lambert_branch", domain=Integers)
    w = Symbol("lambert_argument")
    assert lambert_w(w) == lambert_w(w, branch=0)
    assert lambert_w(w, branch=k) != lambert_w(w)
    assert Expression.parse("lambert_w(0)") == Integer(0)
    assert lambert_w(E) == Integer(1)
    assert lambert_w(-1 / E, branch=-1) == lambert_w(-1 / E) == Integer(-1)
    with pytest.raises(InvalidArgument, match="integer"):
        lambert_w(w, branch=w)
    with pytest.raises(InvalidArgument, match="integer"):
        lambert_w(w, branch=E)
    with pytest.raises(Undefined):
        lambert_w(0, branch=-1)


@pytest.mark.parametrize("name", ["sinh", "cosh", "tanh"])
def test_hyperbolic_imaginary_folding_does_not_expand_unknown_angles(name):
    from verin import Integers

    function = getattr(verin, name)
    n = Symbol("imaginary_angle_integer", domain=Integers)
    for angle in (I * pi / 7, I * x, I * pi * n):
        call = function(angle)
        assert call.function == Expression.parse(name)
        assert call.arguments == (angle,)
