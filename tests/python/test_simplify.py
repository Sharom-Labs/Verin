"""The native simplifier's Python options and result."""

from datetime import timedelta

import pytest

from verin import Expression, Integer, InvalidArgument


@pytest.mark.parametrize(("budget", "reason"), [
    (timedelta(0), "time_limit"),
    ({"memory": 0}, "memory_limit"),
    ({"memory": 10**12, "time": timedelta(0)}, "time_limit"),
])
@pytest.mark.parametrize("strategy", ["passes", "search", "portfolio"])
def test_exhausted_budget_returns_the_best_form_so_far(budget, reason, strategy):
    expression = Expression.parse("sin(x)^2 + cos(x)^2")
    report = expression.simplify.report(budget=budget, strategy=strategy)
    assert report.result == expression and report.budget_exhausted
    best = expression.simplify(budget=budget, strategy=strategy)
    label = reason.replace("_", " ")
    assert str(best) == f'incomplete("{label}", simplify({expression}))'
    assert eval(repr(best), {"Expression": Expression}) == best
    assert best.evaluate() == Integer(1)
    assert best.simplify(budget=timedelta(seconds=1)) == Integer(1)
    for result in [best, expression.simplify.lazy(budget=budget, strategy=strategy)]:
        assert not result.is_complete()
        (part,) = result.incomplete_parts()
        assert part.part == best
        assert part.reason == reason
        assert part.hint == "call again with a larger limit to continue simplifying"
    description = best.describe()
    assert part.hint in description and reason in description
    assert best.simplify() == expression.simplify() == Integer(1)


@pytest.mark.parametrize("budget, error", [(300, TypeError), ({"work": 300}, InvalidArgument)])
def test_numeric_work_budgets_are_rejected(budget, error):
    expression = Expression.parse("sin(x)^2 + cos(x)^2")
    with pytest.raises(error):
        expression.simplify(budget=budget)


@pytest.mark.parametrize("strategy", ["passes", "search", "portfolio"])
@pytest.mark.parametrize(("source", "expected"), [
    ("3*sin(x)^2 + 3*cos(x)^2 + y", "y + 3"),
    ("a*x + b*x + c", "x*(a+b) + c"),
    ("cos(x)*cos(y) + sin(x)*sin(y)", "cos(x - y)"),
    ("2^((pi + 2*I*log(-1 + sqrt(1 - 2*I) + I))^2/4)", None),  # issue_17141_slow
])
def test_existing_workloads_finish_without_a_budget(strategy, source, expected):
    expression = Expression.parse(source)
    report = expression.simplify.report(strategy=strategy)
    assert report.result == expression.simplify(strategy=strategy)
    assert report.result == (expression if expected is None else Expression.parse(expected))
    assert not report.budget_exhausted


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


def test_callable_cost_controls_the_whole_expression():
    expression = Expression.parse("sin(x)/cos(x)")
    assert expression.simplify(cost=lambda _: 0) == expression
    assert expression.simplify(cost=lambda form: len(str(form))) == Expression.parse("tan(x)")
    assert expression.simplify.report(cost=lambda form: len(str(form))).result == Expression.parse("tan(x)")
    with pytest.raises(InvalidArgument, match="nonnegative integer"):
        expression.simplify(cost=lambda _: -1)


@pytest.mark.parametrize("strategy", ["search", "portfolio"])
@pytest.mark.parametrize(("compact", "larger"), [
    ("sin(2*floor_x)", "2*sin(floor_x)*cos(floor_x)"),
    ("cos(floor_x-floor_y)", "cos(floor_x)*cos(floor_y)+sin(floor_x)*sin(floor_y)"),
])
def test_default_extraction_floor_does_not_override_callable_cost(strategy, compact, larger):
    expression = Expression.parse(compact)
    expanded = Expression.parse(larger)
    report = expression.simplify.report(
        method="trig", strategy=strategy, cost=lambda form: int(form != expanded),
        minimum_evidence="proved",
    )
    assert report.result == expanded and report.evidence.level == "proved"


@pytest.mark.parametrize(
    ("input", "expected"),
    [("versine(x)+cos(x)", "1"), ("haversine(2*x)", "sin(x)^2"), ("haversine(x)", "haversine(x)")],
)
def test_uncommon_trig_unfolds_only_when_the_result_is_smaller(input, expected):
    expression = Expression.parse(input)
    assert expression.simplify(method=["uncommon_trig"]) == Expression.parse(expected)
    assert expression.simplify(method=["trig"]) == expression


@pytest.mark.parametrize("strategy", ["search", "portfolio"])
def test_report_explains_rejected_search_without_exposing_its_candidate(strategy):
    expression = Expression.parse("(x + 1)^2")
    report = expression.simplify.report(method="rational", strategy=strategy)
    assert report.result == expression
    assert report.steps
    for step in report.steps:
        assert step.before == expression and step.size_after > step.size_before
        assert not step.accepted and step.after is None and step.evidence is None
    if strategy == "portfolio":
        assert {step.rule for step in report.steps} == {"forward", "reverse"}
    assert not expression.simplify.report(method="trig.matching", strategy=strategy).steps


def test_search_reports_competitors_from_before_guarded_cancellation():
    # Cancellation makes the passes' result a guarded value. The search can
    # still try the original angle in its arithmetic context without losing
    # the denominator restriction.
    e = Expression.parse("sin(2*x) + (z^2-1)/(z-1)")
    baseline = e.simplify()
    report = e.simplify.report(strategy="search")
    assert report.result == baseline == Expression.parse("z + sin(2*x) + 1  (z ≠ 1)")
    assert any(
        not step.accepted and step.size_after > step.size_before
        for step in report.steps
    )


@pytest.mark.parametrize(("source", "expected"), [
    ("cosh(trig_u)+sinh(trig_u)", "exp(trig_u)"),
    ("exp(trig_u)-sinh(trig_u)", "cosh(trig_u)"),
    ("sinh(trig_u)*cosh(trig_v)-cosh(trig_u)*sinh(trig_v)", "sinh(trig_u-trig_v)"),
    ("cosh(trig_u+trig_v)-cosh(trig_u)*cosh(trig_v)", "sinh(trig_u)*sinh(trig_v)"),
    ("8*cos(trig_u)^4-8*cos(trig_u)^2+1", "cos(4*trig_u)"),
])
def test_trig_umbrella_supplies_the_checked_real_angle_contractions(source, expected):
    from verin import Reals, Symbol

    Symbol("trig_u", domain=Reals)
    Symbol("trig_v", domain=Reals)
    expression = Expression.parse(source)
    explicit = Expression.parse(expected)
    report = expression.simplify.report(method="trig", minimum_evidence="proved")
    assert report.result == explicit
    assert expression.simplify(method=["trig.fu", "trig.matching"]) == explicit
    assert expression.simplify(method="trig.matching") != explicit


@pytest.mark.parametrize("strategy", ["search", "portfolio"])
def test_search_can_grow_a_child_to_expose_a_smaller_whole_with_its_poles(strategy):
    e = Expression.parse("sin(2*x)/(sin(x)*cos(x))")
    assert e.simplify(method="trig") == e
    report = e.simplify.report(method="trig", strategy=strategy, minimum_evidence="proved")
    expected = Expression.parse("2  (cos(x) ≠ 0, sin(x) ≠ 0)")
    assert report.result == expected
    assert report.evidence.level == "proved"
    assert any(step.accepted and step.after == report.result for step in report.steps)
    assert report.result.simplify(method="trig", strategy=strategy) == expected
    assert e.simplify(method="logs", strategy=strategy) == e


@pytest.mark.parametrize("strategy", ["search", "portfolio"])
def test_unlimited_search_is_independent_of_threads_and_construction_order(strategy):
    from verin import settings

    a = Expression.parse("sin(2*x)/(sin(x)*cos(x))")
    b = Expression.parse("sin(2*x)/(cos(x)*sin(x))")
    options = dict(method=["trig.matching", "trig.fu"], strategy=strategy)
    with settings(threads=1):
        first = a.simplify.report(**options)
    with settings(threads=4):
        second = b.simplify.report(**options)
    assert not first.budget_exhausted and not second.budget_exhausted
    assert first.result == second.result
    assert [(s.method, s.rule, s.accepted) for s in first.steps] == [
        (s.method, s.rule, s.accepted) for s in second.steps
    ]


def test_named_custom_rules_are_scoped_to_the_call_and_named_in_evidence():
    from verin import InsufficientEvidence, Rule, pattern_variable

    e = Expression.parse("sin(x)")
    x = Expression.parse("x")
    u = pattern_variable("u")
    r = Rule(Expression.parse("sin")(u), becomes=u)
    custom = {"trig.identity": (candidate for candidate in [r])}
    report = e.simplify.report(method="custom.trig", method_custom=custom)
    assert report.result == x
    assert report.evidence.method == "assumes custom.trig.identity"
    step, = report.steps
    assert step.method == "custom.trig.identity" and step.accepted
    assert step.evidence.level != "proved"
    deferred = e.simplify.lazy(method="custom.trig", method_custom={"trig.identity": [r]})
    assert deferred.is_deferred
    assert deferred.evaluate() == report.result
    assert e.simplify() == e
    assert e.simplify(method_exclude="custom", method_custom={"identity": [r]}) == e
    assert e.simplify(method_exclude="all", method_custom={"identity": [r]}) == x
    with pytest.raises(InsufficientEvidence, match=r"custom\.identity"):
        e.simplify(method_custom={"identity": [r]}, checked=True)
    with pytest.raises(InsufficientEvidence, match=r"custom\.identity"):
        e.simplify.report(method_custom={"identity": [r]}, minimum_evidence="proved")
    with pytest.raises(TypeError, match="ordered"):
        e.simplify(method_custom={"identity": {r}})


def test_custom_callable_equal_cost_is_kept_once_and_can_bind_defaults():
    e = Expression.parse("sin(x)")
    other = Expression.parse("cos(x)")

    def swap(term):
        return other if term == e else e if term == other else None

    bound = e.simplify.with_options(method="custom", method_custom={"swap": swap})
    assert bound() == bound.report().result == other
    assert e.simplify(method="all", method_custom={"swap": swap}) == e


def test_exact_checked_custom_rules_can_meet_the_existing_proved_report_level():
    e = Expression.parse("sin(x)^2 + cos(x)^2")
    report = e.simplify.report(
        method="custom", method_custom={"identity": lambda part: Integer(1) if part == e else None},
        checked=True, minimum_evidence="proved",
    )
    assert report.result == Integer(1)
    assert report.evidence.level == "proved"


@pytest.mark.parametrize("cross_coefficient", [4, 2])
def test_checked_custom_square_expansion_requires_the_correct_cross_term(cross_coefficient):
    from verin import InsufficientEvidence

    source = Expression.parse("(log(x) + 2*I*y)^2")
    candidate = Expression.parse(f"log(x)^2 + {cross_coefficient}*I*y*log(x) - 4*y^2")
    options = dict(
        method="custom",
        method_custom={"expansion": lambda part: candidate if part == source else None},
        checked=True,
        cost=lambda part: int(part != candidate),
        minimum_evidence="proved",
    )
    if cross_coefficient == 4:
        report = source.simplify.report(**options)
        assert report.result == candidate and report.evidence.level == "proved"
    else:
        with pytest.raises(InsufficientEvidence, match=r"custom\.expansion"):
            source.simplify.report(**options)


@pytest.mark.parametrize("budget", [timedelta(0), {"memory": 0}])
@pytest.mark.parametrize("case", ["selection", "weights", "custom_rules", "checked"])
def test_reconstructed_simplify_resumes_with_the_original_options(case, budget):
    from verin import InsufficientEvidence, Rule, pattern_variable

    x = Expression.parse("x")
    if case == "weights":
        expression = Expression.parse("sin(x)/cos(x)")
        options = dict(method=["trig.matching"], cost={Expression.parse("tan"): 10})
    elif case == "selection":
        expression = Expression.parse("sin(x)^2+cos(x)^2")
        options = dict(method_exclude="trig", strategy="portfolio")
    else:
        expression = Expression.parse("sin(x)")
        u = pattern_variable("u")
        rule = Rule(Expression.parse("sin")(u), becomes=u)
        options = dict(method="custom", method_custom={"project": [rule]}, checked=case == "checked")
    stopped = expression.simplify(budget=budget, **options)
    assert not stopped.is_complete()
    restored = eval(repr(stopped), {"Expression": Expression, "x": x})
    assert restored == stopped
    if case == "checked":
        with pytest.raises(InsufficientEvidence):
            expression.simplify(**options)
        with pytest.raises(InsufficientEvidence):
            restored.evaluate()
    else:
        expected = expression.simplify(**options)
        assert expected != expression.simplify()
        assert restored.evaluate() == expected


def test_a_reconstructed_opaque_simplify_callback_does_not_fall_back_to_defaults():
    expression = Expression.parse("sin(x)^2+cos(x)^2")
    stopped = expression.simplify(budget=timedelta(0), cost=lambda _: 0)
    restored = eval(repr(stopped), {"Expression": Expression})
    assert not restored.evaluate().is_complete()
