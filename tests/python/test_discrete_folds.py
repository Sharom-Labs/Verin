"""Discrete range and set operations use the same bound value in every format."""

import pytest

from verin import Expression, Integer, InvalidArgument, Rationals, Reals, Symbol


@pytest.mark.parametrize(("a", "b"), [(-4, -2), (-3, 3), (0, 0), (2, 4), (2, 1)])
def test_finite_range_agrees_with_explicit_folds(a, b):
    k = Symbol("fold_index")
    f = 2 * k**2 - k + 1
    assert f.sum(k, (a, b)) == Integer(sum(2 * i**2 - i + 1 for i in range(a, b + 1)))
    expected = 1
    for i in range(a, b + 1):
        expected *= 2 * i**2 - i + 1
    assert f.product(k, (a, b)) == Integer(expected)


@pytest.mark.parametrize("operation", ["sum", "product"])
def test_bound_terms_are_alpha_equivalent_and_do_not_capture(operation):
    k, j, n, x = (Symbol(name) for name in ("fold_k", "fold_j", "fold_n", "fold_x"))
    a = getattr(Expression.parse("sin(fold_k + fold_x)"), operation)(k, (1, n))
    b = getattr(Expression.parse("sin(fold_j + fold_x)"), operation)(j, (1, n))
    assert a == b
    assert set(a.free_symbols()) == {n, x}
    substituted = a.substitute({x: k})
    assert set(substituted.free_symbols()) == {n, k}
    assert substituted == getattr(Expression.parse("sin(fold_j + fold_k)"), operation)(j, (1, n))
    assert Expression.parse(str(a)) == a
    assert ("∑" if operation == "sum" else "∏") in a.to_text("pretty")
    assert (r"\sum" if operation == "sum" else r"\prod") in a.to_latex()
    assert not a.is_complete()


def test_finite_sets_drop_duplicates_and_can_bind_tuples():
    k, j = Symbol("set_fold_k"), Symbol("set_fold_j")
    points = Expression.parse("FiniteSet((2, 3), (5, 1), (2, 3))")
    assert (k * j).sum((k, j), points) == Integer(11)
    assert (k + j).product((k, j), points) == Integer(30)
    with pytest.raises(InvalidArgument, match="countable"):
        k.sum(k, Reals)
    assert not k.sum(k, Rationals).is_complete()
