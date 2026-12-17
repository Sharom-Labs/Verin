"""Solutions from Python: the accessors of `Solution` and `Case`. The
solving itself is tested in Rust (crates/solving)."""

import pytest

from cedar import Case, Expression, InvalidArgument, Integer, Solution, Symbol

x, y, a, b = Symbol("x"), Symbol("y"), Symbol("a"), Symbol("b")
I = Integer


def test_a_finite_solution_is_a_sequence():
    sol = (x**2 - 4).solve(x)
    assert isinstance(sol, Solution)
    assert list(sol) == [I(-2), I(2)]
    lo, hi = sol
    assert (lo, hi) == (I(-2), I(2))
    assert len(sol) == 2 and sol[1] == I(2)
    assert sol.is_finite is True and sol.is_complete
    with pytest.raises(InvalidArgument, match="2 solutions"):
        sol.solution


def test_several_unknowns_give_dicts():
    sol = ((a**2 - 1).equal_to(0) & (b - a - 2).equal_to(0)).solve(a, b)
    assert list(sol) == [{a: I(-1), b: I(1)}, {a: I(1), b: I(3)}]
    assert ((x + y).equal_to(3) & (x - y).equal_to(1)).solve(x, y).solution == {x: I(2), y: I(1)}


def test_a_family_has_free_unknowns_and_a_general_solution():
    sol = (a * x + b - 3 * x - 5).solve(a, b)
    assert sol.free_unknowns == (a,)
    assert sol.general_solution == {b: 5 + 3 * x - a * x}
    assert sol.is_finite is False
    with pytest.raises(InvalidArgument, match="infinite"):
        list(sol)


def test_introduced_symbols_range_over_a_family():
    sol = Expression.parse("sin(x)").solve(x)
    [n] = sol.introduced_symbols
    assert sol.free_unknowns == ()
    assert str(sol.general_solution) == f"{n}·π"


def test_cases_cover_every_parameter_value():
    sol = (a * x - 1).solve(x)
    first, second = sol.cases
    assert isinstance(first, Case)
    assert str(first.condition) == "a ≠ 0" and list(first) == [1 / a]
    assert str(second.condition) == "a = 0" and list(second) == []
    assert sol.when(a.not_equal_to(0)).cases[0].solution == 1 / a
    with pytest.raises(InvalidArgument, match="cases"):
        list(sol)


def test_definedness_and_unsolved_parts():
    assert str(((x + 1) / y).solve(x).definedness) == "y ≠ 0"
    assert (x**2 - 1).solve(x).definedness == (x**2 - 1).solve(x).definedness
    sol = Expression.parse("x*cos(x) - x^2").solve(x)
    assert not sol.is_complete
    assert sol.is_finite is None


def test_unknowns_default_to_the_one_symbol_and_methods_are_checked():
    assert list((x - 3).solve()) == [Integer(3)]
    with pytest.raises(InvalidArgument):
        (x + y).solve()
    with pytest.raises(ValueError, match="gauss"):
        (x - 1).solve(x, method="guass")
