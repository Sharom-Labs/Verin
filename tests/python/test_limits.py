"""Limits from Python: the generated `limit` method, its outcomes (values,
infinities, case splits, a proved nonexistence, the unevaluated limit), and
invalid input. The methods are tested in Rust
(crates/calculus/tests/calculus/limit/)."""

import pytest

from verin import Expression, Integer, InvalidArgument, NoLimit, Piecewise, Reals, Symbol, Workspace, infinity

x = Symbol("x")


def parse(text):
    return Expression.parse(text)


def test_values_and_infinities():
    assert str(parse("sin(x)/x").limit(x, to=0)) == "1"
    assert str(parse("exp(-x)").limit(x, to=infinity)) == "0"
    assert (1 / x).limit(x, to=0, side="right") == infinity
    assert (1 / x).limit(x, to=0, side="left") == -infinity
    assert parse("log(x)").limit(x, to=-1, side="right") == parse("log(-1)")


@pytest.mark.parametrize(
    ("domain", "base", "point", "side", "base_shrinks"),
    [
        (None, "y", "0", "right", True),
        (Reals, "y", "0", "right", True),
        (Reals, "y**2", "0", "both", True),
        (Reals, "2-y", "2", "left", True),
        (Reals, "(y-2)*(y+3)", "2", "right", True),
        (Reals, "y", "∞", "both", False),
    ],
)
def test_a_real_parameter_gives_a_case_split(domain, base, point, side, base_shrinks):
    with Workspace():
        y = Symbol("y", domain=domain)
        a = Symbol("a", domain=Reals)
        result = (parse(base)**a).limit(y, to=parse(point), side=side)
        assert result.is_complete()
        shrunk, grown = Integer(0), parse("∞")
        if not base_shrinks:
            shrunk, grown = grown, shrunk
        for exponent, expected in [(2, shrunk), (0, Integer(1)), (-2, grown)]:
            assert result.substitute({a: Integer(exponent)}) == expected


def test_a_proved_nonexistence_is_a_value():
    with Workspace():
        t = Symbol("t", domain=Reals)
        result = (1 / t).limit(t, to=0)
        assert str(result) == "no_limit(1/t, t, 0, one_sided_limits(-∞, ∞))"
        assert isinstance(result, NoLimit)
        assert not isinstance(result, BaseException)
        assert (result.left, result.right, result.bounds) == (parse("-∞"), parse("∞"), None)
        assert result.is_complete()
        read = Expression.parse(str(result))
        assert read == result
        assert isinstance(read, NoLimit)
        assert read.right == parse("∞")


def test_oscillation_exposes_bounds_rather_than_one_sided_limits():
    with Workspace():
        t = Symbol("t", domain=Reals)
        result = parse("sin(t)").limit(t, to=infinity)
        assert isinstance(result, NoLimit)
        assert result.bounds == [Integer(-1), Integer(1)]
        assert result.left is None and result.right is None


def test_an_undecided_limit_is_unevaluated():
    result = parse("exp(a*x)").limit(x, to=infinity)
    assert str(result) == "limit(exp(a·x), x, ∞)"
    assert not result.is_complete()

    [entry] = result.incomplete_parts()
    assert entry.part == result
    assert entry.reason == "no_method"
    assert entry.hint in result.describe()
    assert entry.hint not in result._repr_html_()
    assert "no_method" in result._repr_html_()
    math, note = result._repr_markdown_().split("\n\n", 1)
    assert math == result._repr_latex_()
    assert entry.reason in note and entry.hint not in note
    assert parse(str(result)) == result


@pytest.mark.parametrize("include_partial", [False, True])
def test_completeness_agrees_with_parts_in_a_piecewise_answer(include_partial):
    with Workspace():
        t = Symbol("t", domain=Reals)
        a = Symbol("a")
        partial = parse("exp(a*t)").limit(t, to=infinity)
        branch = partial if include_partial else Integer(2)
        answer = Piecewise((branch, a.equal_to(1)), otherwise=0)
        parts = answer.incomplete_parts()
        assert answer.is_complete() == (not parts) == (not include_partial)
        assert [entry.part for entry in parts] == ([partial] if include_partial else [])
        html = answer._repr_html_()
        assert (html is not None and "Incomplete" in html) == include_partial
        assert ("Incomplete" in answer._repr_markdown_()) == include_partial


def test_an_undecided_limit_puts_the_approach_below_the_operator():
    result = parse("exp(a*x)").limit(x, to=infinity)
    body, approach = result.to_text("pretty").splitlines()
    assert "lim" in body and "exp(a·x)" in body
    assert approach.strip() == "x → ∞"
    assert result.to_latex() == r"\lim_{x\to \infty} \exp\left(a x\right)"


def test_invalid_input_raises():
    with pytest.raises(InvalidArgument):
        x.limit(x)
    with pytest.raises(InvalidArgument):
        x.limit(x, to=0, side="up")
    with pytest.raises(InvalidArgument):
        x.limit(x, to=infinity, side="left")



def test_an_uncomputed_limit_keeps_the_body_guard_inside_the_limit():
    from verin import sin

    h, a = Symbol("guarded_limit_h", domain=Reals), Symbol("guarded_limit_a")
    result = (a * sin(1 / h)).limit(h, to=0)
    assert not result.is_complete()
    assert str(result).startswith("limit(") and str(result).endswith(")")
