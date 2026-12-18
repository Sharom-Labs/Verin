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


@pytest.mark.parametrize("n", [-2, 0, 1, 3, 8, 17])
def test_closed_forms_agree_with_explicit_folds_at_symbolic_endpoints(n):
    from fractions import Fraction
    from math import prod

    from verin import Integers, Naturals, Rational

    k, upper = Symbol("form_k"), Symbol("form_upper", domain=Integers)
    polynomial = Expression.parse("(2*form_k - 3)^5 + 4*form_k^2 - 2")
    geometric = Expression.parse("3*(1/2)^(2*form_k-1)")
    telescoping = Expression.parse("(2*form_k+3)/(form_k*(form_k+1)*(form_k+2))")
    product = Expression.parse("(2*form_k+2)/(3*form_k+9)")
    # Upper is kept symbolic during method selection, so none of these
    # calls can mistakenly test the finite enumerator instead.
    cases = [
        (polynomial.sum(k, (1, upper)), sum((2*i-3)**5 + 4*i*i - 2 for i in range(1, n+1))),
        (geometric.sum(k, (1, upper)), sum(3*Fraction(1, 2)**(2*i-1) for i in range(1, n+1))),
        (telescoping.sum(k, (1, upper)), sum(Fraction(2*i+3, i*(i+1)*(i+2)) for i in range(1, n+1))),
        (product.product(k, (1, upper)), prod(Fraction(2*i+2, 3*i+9) for i in range(1, n+1))),
    ]
    for formula, answer in cases:
        assert formula.is_complete()
        expected = Fraction(answer)
        assert formula.substitute({upper: Integer(n)}) == Rational(expected.numerator, expected.denominator)
    assert (Integer(1) / (k * (k + 1))).sum(k, Naturals).is_complete() is False


def test_geometric_tail_directions_and_proved_oscillation():
    from verin import Integers, Naturals, NoLimit, infinity

    k = Symbol("geometric_k")
    assert Expression.parse("(1/2)^geometric_k").sum(k, Naturals) == Integer(2)
    assert Expression.parse("2^geometric_k").sum(k, (-infinity, -2)) == Expression.parse("1/2")
    assert Expression.parse("2^geometric_k").sum(k, Integers) == infinity
    assert Expression.parse("(1/2)^abs(geometric_k)").sum(k, Integers) == Integer(3)
    assert not k.sum(k, Integers).is_complete()
    oscillating = Expression.parse("(-1)^geometric_k").sum(k, Naturals)
    assert isinstance(oscillating, NoLimit) and oscillating.is_complete()
    assert oscillating.bounds == [Integer(0), Integer(1)]
    product = Integer(-1).product(k, Naturals)
    assert isinstance(product, NoLimit) and product.is_complete()
    assert product.bounds == [Integer(-1), Integer(1)]
    assert Expression.parse("(1/2)^geometric_k").product(k, Naturals) == Integer(0)
