"""Series expansions from Python: the generated `series_expansion` method and
the series value's questions, the required order, and the parse round trip.
The mathematics is tested in Rust (crates/calculus/tests/calculus/series)."""

import pytest

from verin import Expression, InvalidArgument, Symbol

x = Symbol("x")


def test_series_expansion_keeps_terms_through_up_to():
    s = Expression.parse("exp(x)").series_expansion(x, up_to=3)
    assert str(s) == "1 + x + x²/2 + x³/6 + O(x⁴)"
    assert s.without_big_o() == Expression.parse("1 + x + x^2/2 + x^3/6")
    assert str(s.big_o()) == "O(x⁴)"
    assert s.coefficient_of(x**2) == Expression.parse("1/2")


def test_an_expansion_without_an_order_raises():
    with pytest.raises(InvalidArgument):
        Expression.parse("sin(x)").series_expansion(x)


def test_printed_series_parse_back():
    for s in [
        Expression.parse("sin(x)").series_expansion(x, up_to=4),
        Expression.parse("log(1 + x)").series_expansion(x, up_to=2, side="left"),
        Expression.parse("sqrt(x)").series_expansion(x, up_to=1, side="right"),
        Expression.parse("1/x").series_expansion(x, at=Expression.parse("1"), up_to=2),
    ]:
        assert Expression.parse(str(s)) == s
