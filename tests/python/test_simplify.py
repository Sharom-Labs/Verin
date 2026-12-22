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
    ("2^((pi + 2*I*log(-1 + sqrt(1 - 2*I) + I))^2/4)", "2^arccos(1+I)^2"),
])
def test_existing_workloads_finish_without_a_budget(strategy, source, expected):
    expression = Expression.parse(source)
    report = expression.simplify.report(strategy=strategy)
    assert report.result == expression.simplify(strategy=strategy)
    assert report.result == Expression.parse(expected)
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
    # With just one reciprocal, the local double-angle cancellation
    # cannot match both factors. Search can expand and cancel that one.
    e = Expression.parse("sin(2*x)/sin(x)")
    assert e.simplify(method="trig") == e
    report = e.simplify.report(method="trig", strategy=strategy, minimum_evidence="proved")
    expected = Expression.parse("2*cos(x)  (sin(x) ≠ 0)")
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


def test_components_norm_identity_includes_zero_and_complex_arguments():
    from random import Random

    z = Expression.parse("component_z")
    expression = Expression.parse("sqrt(component_z*conjugate(component_z))")
    report = expression.simplify.report(method="components", minimum_evidence="proved")
    assert report.result == Expression.parse("abs(component_z)")
    assert report.evidence.level == "proved"
    assert sum(step.size_before - step.size_after for step in report.steps if step.accepted) > 0
    rng = Random(128)
    points = [(0, 0), (0, -1), (-1, 0)] + [
        (rng.randint(-9, 9), rng.randint(-9, 9)) for _ in range(12)
    ]
    for a, b in points:
        mapping = {z: Expression.parse(f"{a} + ({b})*I")}
        assert expression.substitute(mapping).expand() == report.result.substitute(mapping)


@pytest.mark.parametrize("strategy", ["search", "portfolio"])
def test_components_search_can_rewrite_a_locally_tied_child(strategy):
    expression = Expression.parse("sqrt(component_z*conjugate(component_z)) + 2")
    target = Expression.parse("abs(component_z) + 2")
    options = dict(method="components", cost=lambda form: int(form != target))
    assert expression.simplify(**options) == expression
    assert expression.simplify(strategy=strategy, **options) == target


@pytest.mark.parametrize(("operator", "first", "otherwise"), [("+", "x + 3", "5"), ("*", "3*x", "6")])
def test_piecewise_zip_keeps_the_order_and_the_definedness(operator, first, otherwise):
    from random import Random

    parse = Expression.parse
    x = parse("x")
    left = "Piecewise((x, x > 1), (2, 1/x > 0), otherwise=3)"
    right = "Piecewise((3, x > 1), (4, 1/x > 0), otherwise=2)"
    original = parse(f"{left} {operator} {right}")
    middle = "6" if operator == "+" else "8"
    expected = parse(f"Piecewise(({first}, x > 1), ({middle}, 1/x > 0), otherwise={otherwise})")
    report = original.simplify.report(method="piecewise", minimum_evidence="proved")
    assert report.result == expected
    assert sum(step.size_before - step.size_after for step in report.steps if step.accepted) > 0
    rng = Random(734)
    for point in [-1, 1, 2, *[rng.randint(1, 20) for _ in range(8)]]:
        mapping = {x: point}
        assert original.substitute(mapping) == report.result.substitute(mapping)
    from verin import Undefined

    for form in (original, report.result):
        with pytest.raises(Undefined):
            form.substitute({x: 0}).evaluate()
    mismatched = parse(f"{left} {operator} " + right.replace("x > 1", "x > 2"))
    assert mismatched.simplify(method="piecewise") == mismatched


@pytest.mark.parametrize("strategy", ["search", "portfolio"])
def test_piecewise_search_can_zip_a_locally_tied_child(strategy):
    expression = Expression.parse("2*(Piecewise((x, x > 1), otherwise=3) + Piecewise((3, x > 1), otherwise=2))")
    target = Expression.parse("2*Piecewise((x + 3, x > 1), otherwise=5)")
    options = dict(method="piecewise", cost=lambda form: int(form != target))
    assert expression.simplify(**options) == expression
    assert expression.simplify(strategy=strategy, **options) == target


def test_radicals_exact_invariants_for_generated_closed_surds():
    from random import Random

    parse = Expression.parse
    rng = Random(12)
    for n in [1, *rng.sample(range(2, 20), 6)]:
        for sign in [-1, 1]:
            radicand = parse(f"{n*n+2} + ({sign*2*n})*sqrt(2)")
            root = parse(f"sqrt({radicand})")
            report = root.simplify.report(method="radicals.denest", minimum_evidence="proved")
            assert report.result != root
            # 1 < sqrt(2) < 2, so only the n=1 negative case flips.
            expected = "sqrt(2) - 1" if n == 1 and sign < 0 else f"{n} + ({sign})*sqrt(2)"
            assert report.result == parse(expected)
            assert (report.result**2).expand() == radicand
            assert sum(step.size_before - step.size_after for step in report.steps if step.accepted) > 0
        denominator = parse(f"{n} + 2*sqrt(2)")
        report = (1 / denominator).simplify.report(method="radicals.rationalize", minimum_evidence="proved")
        assert (report.result * denominator).expand() == Integer(1)
        assert sum(step.size_before - step.size_after for step in report.steps if step.accepted) > 0


@pytest.mark.parametrize("strategy", ["search", "portfolio"])
@pytest.mark.parametrize(("source", "result", "method"), [
    ("sqrt(3 - 2*sqrt(2))", "sqrt(2) - 1", "radicals.denest"),
    ("1 / (1 + sqrt(2))", "sqrt(2) - 1", "radicals.rationalize"),
])
def test_radicals_search_can_rewrite_a_locally_tied_child(strategy, source, result, method):
    expression = Expression.parse(f"2*({source})")
    target = Expression.parse(f"2*({result})")
    options = dict(method=method, cost=lambda form: int(form != target))
    assert expression.simplify(**options) == expression
    assert expression.simplify(strategy=strategy, **options) == target


def test_kronecker_positive_powers_and_partial_indices():
    from random import Random

    parse = Expression.parse
    x, y = parse("x"), parse("y")
    delta = parse("kronecker_delta(x, y)")
    expr = delta**3
    report = expr.simplify.report(method="kronecker", minimum_evidence="proved")
    assert report.result == delta
    assert sum(step.size_before - step.size_after for step in report.steps if step.accepted) > 0
    assert parse("kronecker_delta(x, x)").simplify(method="kronecker") == Integer(1)
    assert (1 / delta).simplify(method="kronecker") == 1 / delta
    rng = Random(303)
    for k in rng.sample(range(-20, 21), 8):
        for l in (k, k + 1):
            env = {x: k, y: l}
            assert expr.substitute(env) == report.result.substitute(env) == Integer(int(k == l))
    # A diagonal contraction must not erase a possible pole of an index.
    partial = parse("kronecker_delta(1/x, 1/x)")
    assert partial.simplify(method="kronecker") == partial


@pytest.mark.parametrize("strategy", ["search", "portfolio"])
def test_kronecker_search_can_rewrite_a_locally_tied_child(strategy):
    expression = Expression.parse("kronecker_delta(x,y)^3 + 2")
    target = Expression.parse("kronecker_delta(x,y) + 2")
    options = dict(method="kronecker", cost=lambda form: int(form != target))
    assert expression.simplify(**options) == expression
    assert expression.simplify(strategy=strategy, **options) == target


@pytest.mark.parametrize("head", ["gamma", "gamma_function"])
def test_gamma_contractions_preserve_proved_positive_real_domains(head):
    from random import Random
    from verin import Symbol, Undefined

    parse = Expression.parse
    x = Symbol("gamma_test_x", domain=parse("PositiveReals"))
    cases = [
        ("recurrence", "gamma(gamma_test_x+1)/gamma(gamma_test_x)", "gamma_test_x"),
        ("duplication", "gamma(2*gamma_test_x)*2^(1-2*gamma_test_x)*sqrt(pi)",
         "gamma(gamma_test_x)*gamma(gamma_test_x+1/2)"),
    ]
    for method, source, expected in cases:
        original = parse(source.replace("gamma(", f"{head}("))
        report = original.simplify.report(method=f"gamma.{method}", minimum_evidence="proved")
        assert report.result == parse(expected.replace("gamma(", f"{head}("))
        assert sum(step.size_before - step.size_after for step in report.steps if step.accepted) > 0
        for n in Random(101).sample(range(1, 20), 6):
            assert original.substitute({x: n}) == report.result.substitute({x: n})
    with pytest.raises(Undefined):
        parse("gamma(0)")


@pytest.mark.parametrize("strategy", ["passes", "search"])
def test_gamma_recurrence_preserves_complex_poles(strategy):
    from verin import Symbol, Undefined

    x = Symbol("x")
    original = Expression.parse("gamma(x+1)/gamma(x)")
    result = original.simplify.report(
        method="gamma.recurrence", strategy=strategy, minimum_evidence="proved",
    ).result
    for valid in ("-3/2", "7"):
        point = Expression.parse(valid)
        assert result.substitute({x: point}).evaluate() == point
    for pole in (0, -1, -7):
        for form in (original, result):
            with pytest.raises(Undefined):
                form.substitute({x: pole}).evaluate()


@pytest.mark.parametrize(("denominator", "expected"), [
    ("factorial_test_n", "gamma(factorial_test_n)"),
    ("gamma(factorial_test_n)", "factorial_test_n"),
])
def test_factorial_ratio_uses_gamma_only_on_a_known_natural_domain(denominator, expected):
    from verin import Symbol, Undefined

    parse = Expression.parse
    n = Symbol("factorial_test_n", domain=parse("Naturals"))
    source = parse(f"factorial(factorial_test_n)/{denominator}")
    result = source.simplify.report(method="gamma", minimum_evidence="proved").result
    assert result != source
    for value in (1, 4, 7):
        assert result.substitute({n: value}) == parse(expected).substitute({n: value})
    with pytest.raises(Undefined):
        result.substitute({n: 0}).evaluate()
    unknown = parse(f"factorial(x)/{denominator.replace('factorial_test_n', 'x')}")
    assert unknown.simplify(method="gamma") == unknown


def test_radical_factoring_handles_more_than_two_pairs():
    parse = Expression.parse
    source = parse("sqrt(2+sqrt(3)+2*sqrt(2)+sqrt(6)+2*sqrt(5)+sqrt(15))")
    expected = parse("sqrt((2+sqrt(3))*(1+sqrt(2)+sqrt(5)))")
    assert source.simplify.report(method="radicals", minimum_evidence="proved").result == expected


def test_exponential_factoring_respects_the_operation_count_and_cost_override():
    parse = Expression.parse
    options = dict(method="powers", minimum_evidence="proved")
    symbolic = parse("exp(x+2)+exp(x+3)")
    assert symbolic.simplify.report(**options).result == parse("exp(x+2)*(1+E)")
    source = parse("exp(-1/2)+exp(-3/2)")
    assert source.simplify.report(**options).result == parse("exp(-3/2)*(1+E)")
    # With one unit per exponential evaluation the two forms tie.
    assert source.simplify(method="powers", cost={parse("exp"): 1}) == source


@pytest.mark.parametrize("head", ["gamma", "gamma_function"])
def test_gamma_reflection_uses_the_proved_open_interval(head):
    parse = Expression.parse
    inside = parse(f"{head}(1/3)*{head}(2/3)")
    outside = parse(f"{head}(-1/3)*{head}(4/3)")
    target = parse("2*pi*sqrt(3)/3")
    options = dict(method="gamma.reflection", cost=lambda form: int(form != target))
    assert inside.simplify.report(minimum_evidence="proved", **options).result == target
    assert outside.simplify(**options) == outside


@pytest.mark.parametrize("strategy", ["search", "portfolio"])
def test_gamma_search_can_rewrite_a_locally_tied_child(strategy):
    expression = Expression.parse("2*hold(1) + gamma(4/3)/gamma(1/3)")
    target = Expression.parse("2*hold(1) + 1/3")
    options = dict(method="gamma.recurrence", cost=lambda form: int(form != target))
    assert expression.simplify(**options) == expression
    assert expression.simplify(strategy=strategy, **options) == target


def test_bessel_integer_order_parity_and_recurrence_are_smaller():
    from math import factorial, fsum
    from random import Random
    from verin import Symbol

    parse = Expression.parse
    x = Symbol("bessel_test_x")
    forms = [
        (parse("bessel_j(2,-bessel_test_x)"), parse("bessel_j(2,bessel_test_x)")),
        (parse("bessel_test_x*bessel_j(0,bessel_test_x)+bessel_test_x*bessel_j(2,bessel_test_x)"),
         parse("2*bessel_j(1,bessel_test_x)")),
    ]
    reports = [source.simplify.report(method="bessel", minimum_evidence="proved") for source, _ in forms]
    for report, (_, expected) in zip(reports, forms):
        assert report.result == expected
        assert sum(s.size_before - s.size_after for s in report.steps if s.accepted) > 0

    def series(n, t):
        return fsum((-1)**k * (t/2)**(2*k+n) / (factorial(k)*factorial(k+n)) for k in range(35))

    # Substitute independent series values, with twelve decimal places kept
    # as scaled integers. At these points the series tail is below rounding.
    for t in Random(179).sample([n for n in range(-5, 6) if n], 7):
        values = {parse(f"bessel_j({n},{u})"): round(10**12 * series(n, u))
                  for n in range(3) for u in (t, -t)}
        for (source, _), report in zip(forms, reports):
            before = source.substitute({x: t}).substitute_exact(values)
            after = report.result.substitute({x: t}).substitute_exact(values)
            assert (Integer(20) - (before - after).magnitude()).sign() == Integer(1)
    assert parse("bessel_j(0,0)") == Integer(1)
    assert parse("bessel_j(2,0)") == Integer(0)


def test_bessel_divided_recurrence_needs_a_nonzero_argument():
    from verin import Symbol

    parse = Expression.parse
    Symbol("bessel_nonzero_x", domain=parse("PositiveReals"))
    inside = parse("bessel_j(0,bessel_nonzero_x)+bessel_j(2,bessel_nonzero_x)")
    outside = parse("bessel_j(0,x)+bessel_j(2,x)")
    target = parse("2*bessel_j(1,bessel_nonzero_x)/bessel_nonzero_x")
    assert inside.simplify(method="bessel", cost=lambda e: int(e != target)) == target
    assert outside.simplify(method="bessel", cost=lambda e: int(e == outside)) == outside


@pytest.mark.parametrize("strategy", ["search", "portfolio"])
def test_bessel_search_can_rewrite_a_locally_tied_child(strategy):
    expression = Expression.parse("bessel_j(-3,x)+3")
    target = Expression.parse("3-bessel_j(3,x)")
    options = dict(method="bessel", cost=lambda form: int(form != target))
    assert expression.simplify(**options) == expression
    assert expression.simplify(strategy=strategy, **options) == target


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


def test_osr_double_angle_grows_a_child_only_in_search():
    expression = Expression.parse("sin(2*x)^2+4*sin(x)^4-4*sin(x)^2")
    for strategy in ("passes", "portfolio"):
        assert expression.simplify(method="trig.matching", strategy=strategy) == expression
    report = expression.simplify.report(
        method="trig.matching", strategy="search", minimum_evidence="proved",
    )
    assert report.result == Expression.parse("0")
    assert report.evidence.level == "proved"
    winner, = (step for step in report.steps if step.accepted)
    assert "OSR.Trigonometry.sinTwoMul_complex" in winner.rule
    assert winner.size_after < winner.size_before


def test_osr_distribution_can_win_the_requested_cost_but_not_default_size():
    factored = Expression.parse("x*(y+z)")
    expanded = Expression.parse("x*y+x*z")
    search = dict(strategy="search", method="rational")
    assert factored.simplify(**search) == factored
    report = factored.simplify.report(
        **search, cost=lambda e: int(e != expanded), minimum_evidence="proved",
    )
    assert report.result == expanded and report.evidence.level == "proved"
    assert any(s.accepted and s.rule == "OSR.Algebra.distribute_complex" for s in report.steps)


def test_osr_real_root_rule_does_not_cross_the_complex_branch():
    # sqrt(z^2) need not be abs(z), for example at z = I.
    expression = Expression.parse("sqrt(osr_complex_z^2)")
    false_target = Expression.parse("abs(osr_complex_z)")
    assert expression.simplify(
        strategy="search", method="rational", cost=lambda e: int(e != false_target),
    ) == expression


@pytest.mark.parametrize("strategy", ["passes", "search"])
@pytest.mark.parametrize(("source", "expected", "regular", "pole"), [
    ("sin(a)**2*sin(b)**2+cos(a)**2*cos(b)**2*tan(a)**2+cos(a)**2",
     "1", {"a": "0", "b": "2"}, {"a": "pi/2", "b": "2"}),
    ("5*abs((x**2-1)/(x-1))", "5*abs(x+1)", {"x": "2"}, {"x": "1"}),
])
def test_arithmetic_simplification_keeps_cancelled_poles(strategy, source, expected, regular, pole):
    from verin import Symbol, Undefined

    parse = Expression.parse

    def bindings(points):
        return {Symbol(name): parse(value) for name, value in points.items()}

    original = parse(source)
    result = original.simplify(strategy=strategy)
    target = parse(expected)
    assert result.operation_count() <= target.operation_count()
    points = bindings(regular)
    assert result.substitute(points).evaluate() == target.substitute(points).evaluate()
    for form in (original, result):
        with pytest.raises(Undefined):
            form.substitute(bindings(pole)).evaluate()


@pytest.mark.parametrize("strategy", ["passes", "search"])
def test_trig_rational_normalization_keeps_complex_poles(strategy):
    from verin import Symbol, Undefined

    parse = Expression.parse
    original = parse("(sin(x)**6+4*sin(x)**4*cos(x)**2+5*sin(x)**2*cos(x)**4+2*cos(x)**6)/(-sin(x)**2-2*cos(x)**2)")
    result = original.simplify(strategy=strategy)
    assert result.operation_count() == 0
    assert result.substitute({Symbol("x"): 0}).evaluate() == Integer(-1)
    # Here cos(x) = I, so sin(x)^2 = 2 and the source denominator is zero.
    with pytest.raises(Undefined):
        result.substitute({Symbol("x"): parse("arccos(I)")}).evaluate()


@pytest.mark.slow
@pytest.mark.parametrize("strategy", ["passes", "search"])
def test_radical_angle_corpus_input_reduces_without_filling_poles(strategy):
    import json
    from pathlib import Path

    from verin import Symbol, Undefined

    fixture = Path(__file__).resolve().parents[2] / "benchmarks/mathematica/simplify.json"
    cases = json.loads(fixture.read_text(encoding="utf-8"))["cases"]
    case = next(row for row in cases if row["id"] == "radical-angle-rational")
    parse = Expression.parse
    source, reference = parse(case["expression"]), parse(case["reference"])
    result = source.simplify(strategy=strategy)
    assert result.operation_count() <= reference.operation_count()
    at = {Symbol("a"): 2, Symbol("x"): parse("1/2"), Symbol("y"): 0, Symbol("z"): 0}
    assert result.substitute(at).evaluate() == reference.substitute(at).evaluate() == Integer(1)
    for point in ({Symbol("x"): 1}, {Symbol("y"): -1}):
        for form in (source, result):
            with pytest.raises(Undefined):
                form.substitute(at | point).evaluate()


@pytest.mark.parametrize(("source", "target", "point", "poles"), [
    ("sin(2*x)/(sin(x)*cos(x))", "2", "pi/4", ["0", "pi/2"]),
    ("sin(2*x)**2/(sin(x)**3*cos(x)**2)", "4/sin(x)", "pi/2 - pi/6", ["0", "pi/2"]),
    ("sinh(2*x)/(sinh(x)*cosh(x))", "2", "1", ["0", "I*pi/2"]),
])
def test_passes_cancel_double_angles_without_filling_either_pole(source, target, point, poles):
    from verin import Symbol, Undefined

    parse = Expression.parse
    x = Symbol("x")
    original, target = parse(source), parse(target)
    result = original.simplify()
    assert result.operation_count() <= target.operation_count()
    assert result.substitute({x: parse(point)}).evaluate() == target.substitute({x: parse(point)}).evaluate()
    for pole in poles:
        with pytest.raises(Undefined):
            result.substitute({x: parse(pole)}).evaluate()


@pytest.mark.parametrize("strategy", ["passes", "search"])
def test_absorbing_a_scalar_into_a_binomial_reduces_a_fraction_without_filling_its_pole(strategy):
    from verin import Symbol, Undefined

    parse = Expression.parse
    x = Symbol("x")
    original = parse("2*(1-cos(pi*x))/(pi*x)")
    result = original.simplify(strategy=strategy)
    assert result.operation_count() < original.operation_count()
    assert result.substitute({x: 1}).evaluate() == parse("4/pi").evaluate()
    with pytest.raises(Undefined):
        result.substitute({x: 0}).evaluate()


@pytest.mark.parametrize("strategy", ["passes", "search"])
@pytest.mark.parametrize("coefficient", [2, 5])
def test_factored_affine_content_is_not_repeated_inside_the_product(strategy, coefficient):
    parse = Expression.parse
    original = parse(f"(x + 2*y)*({coefficient}*x + {coefficient})")
    factored = parse(f"{coefficient}*(x + 2*y)*(x + 1)")
    assert original.simplify.report(strategy=strategy, minimum_evidence="proved").result == factored
