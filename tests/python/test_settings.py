"""`with settings(...)`: scopes per thread and async task, and limits."""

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


def test_zero_call_time_budget_returns_an_incomplete_rational():
    stopped = Rational(2, 3, budget={"time": timedelta(0)})
    assert_time_limit(stopped)
    assert Expression.parse(str(stopped)) == stopped
    assert eval(repr(stopped), {"Expression": Expression}) == stopped
    assert "time_limit" in stopped._repr_markdown_().split("\n\n", 1)[1]
    assert Rational(2, 3, budget={"time": timedelta(seconds=1)}).is_complete()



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
