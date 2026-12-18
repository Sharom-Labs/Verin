"""The inverse trigonometric and hyperbolic functions from Python: parsing,
printing, exact values, guards, and errors. The mathematics is tested in
Rust (crates/elementary-functions/tests)."""

import pytest

from verin import Expression, Symbol, Undefined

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
