"""Infinite values from Python: the constants, their class, arithmetic at
construction, printing and parsing, and expansions at infinity. The rules
are tested in Rust (crates/core-functions/tests/core-functions/infinities.rs)."""

import pytest

from cedar import (
    Expression,
    ExtendedComplexes,
    ExtendedReals,
    InfiniteValue,
    Matrix,
    InvalidArgument,
    Integer,
    NotPolynomial,
    Number,
    Symbol,
    Undefined,
    Workspace,
    complex_infinity,
    infinity,
)

x = Symbol("x")


def test_infinities_are_infinite_values_not_numbers():
    for value in [infinity, -infinity, complex_infinity]:
        assert isinstance(value, InfiniteValue)
        assert not isinstance(value, Number)
    assert str(infinity) == "∞"
    assert str(-infinity) == "-∞"
    assert str(complex_infinity) == "complex_infinity"


def test_arithmetic_at_construction():
    assert infinity + 1 == infinity
    assert 2 * infinity == infinity
    assert -3 * infinity == -infinity
    assert 1 / infinity == Integer(0)
    assert infinity**2 == infinity
    assert (-infinity) ** 3 == -infinity
    assert Integer(2) ** -infinity == Integer(0)
    assert str(x * infinity) == "x·∞"
    assert str(x - infinity) == "x - ∞"


@pytest.mark.parametrize(
    "build",
    [
        lambda: infinity - infinity,
        lambda: 0 * infinity,
        lambda: complex_infinity + complex_infinity,
        lambda: Integer(1) ** infinity,
    ],
)
def test_undetermined_forms_raise(build):
    with pytest.raises(Undefined):
        build()


def test_parse_round_trip():
    for value in [infinity, -infinity, complex_infinity, x - infinity]:
        assert Expression.parse(str(value)) == value
    assert Expression.parse("infinity") == infinity


def test_series_expansion_at_infinity():
    s = (x / (x + 1)).series_expansion(x, at=infinity, up_to=2)
    assert str(s) == "1 - 1/x + 1/x² + O(1/x³, x → ∞)"
    assert Expression.parse(str(s)) == s
    s = (x / (x + 1)).series_expansion(x, at=-infinity, up_to=1)
    assert str(s) == "1 - 1/x + O(1/x², x → -∞)"


def test_polynomial_algebra_stays_off_infinities():
    # Distributing would change where the value is defined:
    # (x + 1)·∞ is ∞ for -1 < x < 0, but x·∞ + ∞ is undefined there.
    e = (x + 1) * infinity
    assert e.expand() == e
    with pytest.raises(NotPolynomial):
        (x * infinity - infinity).factor()


def test_no_derivative_through_an_infinity():
    with pytest.raises(InvalidArgument):
        (x * infinity).derivative(x)


def test_symbols_that_may_be_infinite_get_no_field_laws():
    # Nothing proves a symbol in ExtendedReals finite: x - x is undefined
    # at x = ±∞, so no operation may give 0.
    with Workspace():
        e = Symbol("e", domain=ExtendedReals)
        assert str((e - e).expand()) == "e - e"
        assert ((e + 1) ** 2 - e**2).expand() == (e + 1) ** 2 - e**2
        assert (e - e).simplify() == e - e
        for value in [e / e, (e**2 - 1) / (e - 1)]:
            with pytest.raises(NotPolynomial):
                value.cancel()
        assert not (e + 1).equal_to(e).solve(e).is_complete
        w = Symbol("w", domain=ExtendedComplexes)
        assert not (w + 1).equal_to(w).solve(w).is_complete
        # Left as built (e - e is undefined at ±∞), never 0.
        assert str(Matrix([[e, 1], [e, 1]]).determinant()) != "0"
        with pytest.raises(NotPolynomial):
            Matrix([[e]]).inverse()
