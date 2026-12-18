"""Piecewise values from Python: the constructor, printing, substitution,
derivatives, and the completeness query. The behaviour is tested in Rust
(crates/core-functions, rewriting, calculus, and checking)."""

import pytest

from verin import Condition, Expression, Integer, Piecewise, Symbol, Undefined

x = Symbol("x")
y = Symbol("y")


def test_constructor_and_printed_forms():
    e = Piecewise((1, x.not_equal_to(0)), otherwise=0)
    assert repr(e) == "Piecewise((1, x.not_equal_to(0)), otherwise=0)"
    assert str(e) == "Piecewise((1, x ≠ 0), otherwise=0)"
    assert eval(repr(e)) == e
    assert Expression.parse(str(e)) == e
    assert e.to_latex() == (
        "\\begin{cases} 1 & \\text{if } x \\neq 0 \\\\ 0 & \\text{otherwise} \\end{cases}"
    )


def test_pretty_puts_the_conditions_next_to_their_branches():
    e = Piecewise((x / 2, x.not_equal_to(0)), otherwise=0)
    numerator, bar, denominator, otherwise = e.to_text("pretty").splitlines()
    assert numerator.startswith("⎧") and "x" in numerator
    assert "─" in bar and "if x ≠ 0" in bar
    assert "2" in denominator
    assert otherwise.startswith("⎩") and "0" in otherwise and "otherwise" in otherwise


def test_guards_stay_on_their_branch():
    e = Piecewise((x / x, y.greater_than(0)), otherwise=2)
    assert repr(e) == (
        "Piecewise((Integer(1).assume(x.not_equal_to(0)), y.greater_than(0)), otherwise=2)"
    )
    assert eval(repr(e)) == e


def test_substitution_chooses_a_branch():
    e = Piecewise((1 / x, x.not_equal_to(0)), otherwise=5)
    assert e.substitute({x: 0}) == Integer(5)
    assert e.substitute({x: 2}) == Integer(1) / 2
    with pytest.raises(Undefined):
        Piecewise((x, y.greater_than(0))).substitute({y: -1})


def test_derivative_per_branch():
    e = Piecewise((x**2, y.greater_than(0)), otherwise=x**3)
    assert e.derivative(x) == Piecewise((2 * x, y.greater_than(0)), otherwise=3 * x**2)


def test_is_complete():
    assert Piecewise((x, y.greater_than(0)), otherwise=0).is_complete()


def test_conditions_must_be_conditions():
    with pytest.raises(TypeError, match="Python bool"):
        Piecewise((1, True))
    with pytest.raises(TypeError, match="pair"):
        Piecewise(1)
    assert Piecewise((1, Condition.true)) == Integer(1)


def test_saved_and_loaded(tmp_path):
    from verin import load, save

    e = Piecewise((x / x, y.greater_than(0)), (x, y.equal_to(0)), otherwise=y)
    save(tmp_path / "piecewise.verin", value=e, include_cache=False)
    assert load(tmp_path / "piecewise.verin", merge=True)["value"] == e
