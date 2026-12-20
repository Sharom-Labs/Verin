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


def test_distribution_counts_lexicographic_products_and_preserves_the_original_at_the_cap():
    from verin import InvalidArgument, Reals

    u, v = Symbol("piece_u", domain=Reals), Symbol("piece_v", domain=Reals)
    a = Piecewise((2, u.greater_than(0)), otherwise=3)
    b = Piecewise((2, v.greater_than(0)), otherwise=3)
    e = a**b
    folded = e.distribute_piecewise(maximum_branches=4)
    assert folded.is_complete()
    for p, q, expected in [(1, 1, 4), (1, 0, 8), (0, 1, 9), (0, 0, 27)]:
        assert folded.substitute({u: p, v: q}) == Integer(expected)
    stopped = e.distribute_piecewise(maximum_branches=3)
    assert not stopped.is_complete()
    [part] = stopped.incomplete_parts()
    assert part.reason == "branch_limit"
    assert "branch limit" in str(stopped)
    assert stopped.distribute_piecewise(maximum_branches=4) == folded
    assert Expression.parse(str(stopped)).distribute_piecewise() == folded
    with pytest.raises(InvalidArgument, match="nonnegative"):
        e.distribute_piecewise(maximum_branches=-1)


def test_distribution_zips_identical_conditions_including_the_fallback():
    c = x.equal_to(0)
    e = Piecewise((2, c), otherwise=3) ** Piecewise((3, c), otherwise=2)
    assert e.distribute_piecewise(maximum_branches=2) == Piecewise((8, c), otherwise=9)


def test_distribution_does_not_fall_through_on_an_undefined_chosen_branch():
    c, d = x.equal_to(0), y.equal_to(0)
    denominator = Piecewise((0, d), otherwise=2)
    e = Piecewise((1 / denominator, c), otherwise=5)
    folded = e.distribute_piecewise()
    assert folded.substitute({x: 1, y: 0}) == Integer(5)
    assert folded.substitute({x: 0, y: 1}) == Integer(1) / 2
    with pytest.raises(Undefined):
        folded.substitute({x: 0, y: 0})


def test_distribution_does_not_read_a_nested_test_in_an_unselected_branch():
    branch = Piecewise((7, (1 / y).greater_than(0)), otherwise=8)
    e = Piecewise((branch + 1, x.equal_to(0)), otherwise=10)
    folded = e.distribute_piecewise()
    assert folded.substitute({x: 1, y: 0}) == Integer(10)
    assert folded.substitute({x: 0, y: 1}) == Integer(8)
    assert folded.substitute({x: 0, y: -1}) == Integer(9)
    with pytest.raises(Undefined):
        folded.substitute({x: 0, y: 0})
