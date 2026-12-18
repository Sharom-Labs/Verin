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


def test_cost_can_make_a_trig_rewrite_more_expensive():

    expression = Expression.parse("sin(x)/cos(x)")
    matching = {"method": ["trig.matching"]}
    assert expression.simplify(**matching) != expression
    assert expression.simplify(**matching, cost={Expression.parse("tan"): 10}) == expression


def test_report_preserves_result_and_provides_independent_evidence():
    expression = Expression.parse("sin(x)^2 + cos(x)^2")
    report = expression.simplify.report(method=["trig.matching"], minimum_evidence="proved")
    assert report.result == expression.simplify() == Integer(1)
    assert not report.budget_exhausted
    assert report.evidence.level == "proved"
    (step,) = report.steps
    assert (step.method, step.before, step.after) == ("trig.matching", expression, Integer(1))
    assert step.accepted and step.size_after < step.size_before


def test_report_marks_time_exhaustion_without_fabricating_steps():
    expression = Expression.parse("sin(x)^2 + cos(x)^2")
    report = expression.simplify.report(budget=timedelta(0))
    assert report.result == expression
    assert report.budget_exhausted and not report.steps and report.evidence is None
