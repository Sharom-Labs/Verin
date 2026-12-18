"""The native simplifier's Python options and result."""

from datetime import timedelta

import pytest

from cedar import Expression, Integer, InvalidArgument


@pytest.mark.parametrize("budget", [0, timedelta(0), {"work": 1000, "time": timedelta(0)}])
def test_exhausted_budget_returns_the_best_form_so_far(budget):
    expression = Expression.parse("sin(x)^2 + cos(x)^2")
    assert expression.simplify(budget=budget) == expression
    assert expression.simplify() == Integer(1)


def test_negative_duration_is_rejected():
    expression = Expression.parse("sin(x)^2 + cos(x)^2")
    with pytest.raises(InvalidArgument, match="nonnegative"):
        expression.simplify(budget=timedelta(microseconds=-1))
