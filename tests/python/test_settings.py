"""`with settings(...)`: scopes per thread and async task, and limits."""

import ast
import asyncio
import random
import threading
from datetime import timedelta

import pytest

from verin import Expression, Rational, Settings, UnknownName, settings


def rational_operands():
    generator = random.Random(7)
    return generator.getrandbits(32_000) | 1, generator.getrandbits(32_000) | 1


def assert_time_limit(result):
    assert not result.is_complete()
    (part,) = result.incomplete_parts()
    assert part.reason == "time_limit"
    assert "larger" in part.hint


def test_settings_are_immutable_values_with_a_readable_repr():
    precise = settings(digits=50, time_limit=2)
    assert isinstance(precise, Settings)
    assert repr(precise) == "settings(digits=50, time_limit=2)"


@pytest.mark.parametrize("operation", ["rational", "numeric"])
def test_zero_call_time_budget_returns_an_incomplete_expression(operation):
    if operation == "rational":
        def call(budget):
            return Rational(2, 3, budget=budget)
    else:
        source = Expression.parse("sqrt(2)")

        def call(budget):
            return source.numeric(bits=19, budget=budget)

    stopped = call({"time": timedelta(0)})
    assert_time_limit(stopped)
    assert Expression.parse(str(stopped)) == stopped
    assert eval(repr(stopped), {"Expression": Expression}) == stopped
    assert "time_limit" in stopped._repr_markdown_().split("\n\n", 1)[1]
    assert call({"time": timedelta(seconds=1)}).is_complete()


def test_lazy_call_budget_covers_its_deferred_operands():
    from verin import Integer, Symbol

    x = Symbol("budget_operand")
    inner = (x + 1).expand.lazy()
    outer = inner.derivative.lazy(x, budget=timedelta(0))
    assert_time_limit(outer.evaluate())
    assert_time_limit(outer)

    assert outer.is_deferred and inner.is_deferred
    assert inner.derivative.lazy(x, budget=timedelta(seconds=1)).evaluate() == Integer(1)


def test_a_time_limit_ends_with_its_block():
    operands = rational_operands()
    with settings(time_limit=timedelta(microseconds=1)):
        result = Rational(*operands, budget={"time": timedelta(seconds=1)})
    assert_time_limit(result)
    assert Rational(2, 3).is_complete()


def test_scopes_are_per_thread():
    operands = rational_operands()
    seen = []

    def other_thread():
        seen.append(Rational(3, 6))

    with settings(time_limit=0.000001):
        worker = threading.Thread(target=other_thread)
        worker.start()
        worker.join()
        result = Rational(*operands)
    assert_time_limit(result)
    assert seen == [Rational(1, 2)]


def test_scopes_are_per_async_task():
    operands = rational_operands()

    async def limited():
        with settings(time_limit=0.000001):
            await asyncio.sleep(0)
            result = Rational(*operands)
        assert_time_limit(result)

    async def unlimited():
        await asyncio.sleep(0)
        return Rational(1, 3)

    async def both():
        return await asyncio.gather(limited(), unlimited())

    assert asyncio.run(both())[1] == Rational(1, 3)


def test_nested_scopes_combine():
    operands = rational_operands()
    with settings(time_limit=0.000001):
        with settings(digits=30):
            result = Rational(*operands)
    assert_time_limit(result)


def test_misspelled_choices_suggest_the_closest():
    with pytest.raises(UnknownName) as raised:
        settings(rounding="toward_zer")
    assert raised.value.suggestions == ["toward_zero"]


def test_invalid_values_raise():
    with pytest.raises(ValueError):
        settings(digits=10, bits=40)
    with pytest.raises(ValueError):
        settings(time_limit=0)
    with pytest.raises(TypeError):
        settings(threads=True)
    with pytest.raises(TypeError):
        settings(precision=10)


@pytest.mark.parametrize("power", [12, 20, 40])
def test_stopped_factor_prints_and_round_trips_as_an_inert_invocation(power, capsys):
    x = Expression.parse("x")
    source = x**power - 1
    stopped = source.factor(budget=timedelta(0))
    expected = f'incomplete("time limit", factor({source}))'
    assert str(stopped) == expected
    stopped.print()
    assert capsys.readouterr().out == expected + "\n"
    assert Expression.parse(expected) == stopped
    assert eval(repr(stopped), {"Expression": Expression}) == stopped
    assert_time_limit(stopped)
    assert str(stopped) in repr(stopped).replace(r'\"', '"')
    assert stopped.incomplete_parts()[0].hint not in repr(stopped)
    with settings(time_limit=1):
        assert stopped.evaluate() == source.factor()


def test_a_stopped_exact_evaluation_can_be_retried():
    from math import factorial
    from verin import Integer

    source = Expression.parse("factorial(2000)")
    with settings(time_limit=0.000001):
        stopped = source.evaluate()
    assert_time_limit(stopped)
    assert stopped.evaluate() == Integer(factorial(2000))


def test_the_scoped_timeout_prints_a_reason_before_the_factor_call(capsys):
    x = Expression.parse("x")
    polynomial = x**40 - 1
    with settings(time_limit=0.000001):
        stopped = polynomial.factor()
    stopped.print()
    assert capsys.readouterr().out == 'incomplete("time limit", factor(x⁴⁰ - 1))\n'
    assert_time_limit(stopped)


def test_stopped_integration_formats_the_method_as_text_not_an_integer():
    x = Expression.parse("x")
    source = Expression.parse("exp(x^2)")
    for method, spelling in [("auto", ""), ("power_rule", ', "power_rule"')]:
        stopped = source.integrate(x, method=method, budget=timedelta(0))
        assert str(stopped) == f'incomplete("time limit", integral({source}, x{spelling}))'
        assert eval(repr(stopped), {"Expression": Expression}) == stopped
        assert_time_limit(stopped)


def test_stopped_definite_integration_keeps_its_bounds():
    x = Expression.parse("x")
    source = Expression.parse("x^2")
    stopped = source.integrate(x, over=(0, 2), budget=timedelta(0)).evaluate()
    assert_time_limit(stopped)
    rebuilt = eval(repr(stopped), {"Expression": Expression, "x": x})
    with settings(time_limit=1):
        assert rebuilt.evaluate() == Rational(8, 3)


def test_incomplete_reason_spelling_is_exact_and_the_head_is_inert():
    stopped = Expression.parse('incomplete("interrupted", _exp(x))')
    assert str(stopped) == 'incomplete("interrupted", _exp(x))'
    assert not stopped.is_complete()
    assert stopped.incomplete_parts()[0].reason == "interrupted"
    assert eval(repr(stopped), {"Expression": Expression}) == stopped
    with pytest.raises(UnknownName, match="time limit") as error:
        Expression.parse('incomplete("time lmit", factor(x))')
    assert error.value.suggestions == ["time limit"]


def test_evaluation_does_not_materialize_inputs_of_an_unretryable_marker():
    stopped = Expression.parse('incomplete("interrupted", unavailable(hold(x), factorial(3000)))')
    assert stopped.evaluate() == stopped


@pytest.mark.slow
@pytest.mark.parametrize("operation", ["factor", "integrate", "hermite"])
def test_a_resource_stop_keeps_earned_work_and_continues_only_the_remainder(operation):
    x = Expression.parse("x")
    if operation == "factor":
        source = x**41 - x
        run = source.factor
        expected_part = 'incomplete("time limit", factor(x⁴⁰ - 1))'
        expected = f"x·{expected_part}"
    elif operation == "hermite":
        source = Expression.parse("1/(x^5 + 1)^2")

        def run(**kwargs):
            return source.integrate(x, method="hermite", **kwargs)

        expected_part = 'incomplete("time limit", integral(4/(5·(x⁵ + 1)), x, "hermite"))'
        # There is no step budget in the Python settings. Replay the saved
        # partial result rather than trying to hit the Hermite deadline window.
        known = Expression.parse("x/(5*(x^5 + 1))")
        rest = Expression.parse("4/(5*(x^5 + 1))")
        stopped = known + Expression.parse(expected_part)
    else:
        source = Expression.parse("1 + x^3 + exp(x)*x^7 + 1/(x^5 + 1)")

        def run(**kwargs):
            return source.integrate(x, **kwargs)

        expected_part = 'incomplete("time limit", integral(exp(x)·x⁷ + 1/(x⁵ + 1), x))'
        expected = f"x⁴/4 + x + {expected_part}"
    if operation != "hermite":
        # Catch the window after cheap progress and before the expensive tail.
        # Try several deadlines rather than pin a platform's absolute timings.
        for us in sorted({round(50 * 1.15**step) for step in range(41)}):
            stopped = run(budget=timedelta(microseconds=us))
            if str(stopped) == expected:
                break
        else:
            pytest.fail(f"expected a stopped result with completed pieces; last result: {stopped}")
    (part,) = stopped.incomplete_parts()
    assert str(part.part) == expected_part
    assert part.reason == "time_limit"
    restored = eval(repr(stopped), {"Expression": Expression, "x": x})
    assert restored == stopped
    if operation == "hermite":
        continued = restored.evaluate()
        assert continued == known + rest.integrate(x, method="hermite")
        assert_same_hermite_value_and_domain(x, continued, run().evaluate())
    else:
        with settings(time_limit=1):
            continued = restored.evaluate()
        assert continued == run().evaluate()


def assert_same_hermite_value_and_domain(x, continued, fresh):
    from verin import Integer, Undefined

    # Compare values at exact points where the logarithms are defined. A
    # simplified difference can be zero without its guards being identical.
    for point in (Integer(0), Rational(1, 2), Integer(2)):
        a, b = (result.substitute({x: point}).evaluate() for result in (continued, fresh))
        assert (a - b).simplify().equal_to(0).always() is True

    def guards(result):
        # The round-trippable Python form exposes guards as outer `.assume`
        # calls. Read only the conditions, not the antiderivative itself.
        import verin

        node = ast.parse(repr(result), mode="eval").body
        conditions = set()
        while (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
               and node.func.attr == "assume"):
            code = compile(ast.Expression(node.args[0]), "<guard>", "eval")
            conditions.add(eval(code, vars(verin), {"x": x}))
            node = node.func.value
        return conditions

    polynomial = x**5 + 1
    pole = polynomial.equal_to(0)
    nonpole = polynomial.not_equal_to(0)
    # Excluding the poles adds no restriction to either antiderivative.
    # With that redundant condition removed, compare just the guard sets.
    for result in (continued, fresh):
        assert result.allows(pole) is False
        for point in (Integer(-1), Integer(-2)):
            with pytest.raises(Undefined):
                result.substitute({x: point}).evaluate()
    continued_guards, fresh_guards = (guards(result) - {nonpole} for result in (continued, fresh))
    assert continued_guards == fresh_guards


def test_eager_recording_finds_the_certificate_and_validates_its_claim():
    from verin import Symbol

    x = Symbol("record_x")
    source = x**2 - 1
    expected = (x - 1) * (x + 1)
    with settings(recording=True) as cfg:
        factored = source.factor()
        assert factored == expected
        trace = cfg.recording.trace(factored)
        certificate = cfg.recording.certificate(factored)
        checked, level = cfg.recording.certify(factored)
    assert trace[-1].method == "factor"
    assert trace[-1].before == source and trace[-1].after == expected
    assert certificate.kind == "factorization"
    assert certificate.claim == source.equal_to(factored)
    assert checked == certificate and level == "verin_proved"
    assert any(step.check() == level for step in trace if step.method == "factor")
    assert trace.first_refuted() is None
    assert cfg.recording.certificate(factored) == certificate


def test_recording_follows_settings_overlays_but_reentering_starts_a_new_trace():
    from verin import Integer, InvalidArgument

    template = settings(recording=True)
    assert template.recording is None
    with template as first:
        with settings(digits=22):
            six = Integer(2) * Integer(3)
        with settings(recording=False) as off:
            thirty_five = Integer(5) * Integer(7)
            assert off.recording is None
    steps = first.recording.trace(six)
    assert any(step.method == "multiply" and step.after == six and step.check() == "verin_proved" for step in steps)
    assert not first.recording.trace(thirty_five)
    with template as second:
        assert not second.recording.trace(six)
        with pytest.raises(InvalidArgument, match="no recorded operation"):
            second.recording.certificate(six)


@pytest.mark.parametrize("operation", ["rational", "expand", "derivative", "numeric", "degree", "subresultants", "always", "undecided"])
def test_retry_replays_declared_arguments_and_returns_the_original_result_type(operation):
    x = Expression.parse("x")
    from verin import subresultants

    expression = (x + 1)**3
    call = {
        "rational": lambda **kwargs: Rational(123, 456, **kwargs),
        "expand": lambda **kwargs: expression.expand(**kwargs).evaluate(),
        "derivative": lambda **kwargs: expression.derivative(x, order=2, **kwargs),
        "numeric": lambda **kwargs: Expression.parse("pi").numeric(bits=40, **kwargs),
        "degree": lambda **kwargs: expression.degree([x], **kwargs),
        "subresultants": lambda **kwargs: subresultants(expression, x**2 - 1, x, **kwargs),
        "always": lambda **kwargs: Expression.parse("2 > 1").always(**kwargs),
        "undecided": lambda **kwargs: (x**2 >= 0).always(**kwargs),
    }[operation]
    stopped = call(budget=timedelta(0))
    assert_time_limit(stopped)
    reconstructed = eval(repr(stopped), {"Expression": Expression})
    with settings(time_limit=1):
        assert type(reconstructed.evaluate()) is type(call())
        assert reconstructed.evaluate() == call()


@pytest.mark.slow
@pytest.mark.parametrize("text, earned, residual, guarded", [
    ("(x + 2)^3*(x^60 - 1)", None, "(x + 2)³", False),
    ("(x^8 - 1)/(x^60 - 2)", "(x - 1)", "1/(x⁶⁰ - 2)", False),
    ("(x^8 - 1)/(x^60 - 2)", "(x - 1)", "1/(x⁶⁰ - 2)", True),
    ("(y+1)*(x^6+x*y^9+2)*(x^7+x*y^10+3)", "(y + 1)", None, False),
])
def test_factor_continues_each_exact_decomposition(text, earned, residual, guarded):
    source = Expression.parse(text)
    x = Expression.parse("x")
    if guarded:
        source = source.assume(x.not_equal_to(0))
    expected = source.factor()
    for us in sorted({round(40 * 1.1**step) for step in range(66)}):
        stopped = source.factor(budget=timedelta(microseconds=us))
        parts = stopped.incomplete_parts()
        if not parts or (len(parts) == 1 and stopped == parts[0].part):
            continue
        visible = str(stopped)
        if earned and all(earned not in piece for piece in visible.split('·') if 'incomplete' not in piece):
            continue
        if residual and not any(residual in str(part.part) for part in parts):
            continue
        break
    else:
        pytest.fail(f"no matching decomposition survived a stop for {text}")
    assert all(part.reason == "time_limit" for part in parts)
    rebuilt = eval(repr(stopped), {"Expression": Expression, "x": Expression.parse("x"), "y": Expression.parse("y")})
    with settings(time_limit=1):
        assert rebuilt.evaluate() == expected


@pytest.mark.parametrize("operation", ["explicit domain", "modulus", "definite integral"])
def test_certifying_a_valid_call_without_a_claim_reports_insufficient_evidence(operation):
    from verin import InsufficientEvidence, Reals, Symbol, settings

    x = Symbol("unsupported_certificate_argument")
    with settings(recording=True) as cfg:
        if operation == "explicit domain":
            result = (x**2).equal_to(1).solve(x, domain=Reals)
        elif operation == "modulus":
            result = (x**2).equal_to(1).solve(x, modulus=7)
        else:
            result = (x**2).integrate(x, over=(0, 1)).evaluate()
        with pytest.raises(InsufficientEvidence, match="unsupported"):
            cfg.recording.certify(result)
