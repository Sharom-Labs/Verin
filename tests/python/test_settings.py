"""`with settings(...)`: scopes per thread and async task, and limits."""

import asyncio
import threading
from datetime import timedelta

import pytest

from verin import Rational, Settings, Symbol, UnknownName, settings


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
    assert_time_limit(Rational(2, 3, budget={"time": timedelta(0)}))
    assert Rational(2, 3, budget={"time": timedelta(seconds=1)}).is_complete()


def test_a_time_limit_ends_with_its_block():
    x = Symbol("x")
    expression = (x + 1) ** 64
    with settings(time_limit=timedelta(microseconds=1)):
        result = expression.expand(budget={"time": timedelta(seconds=1)})
    assert_time_limit(result)
    assert (x + 1).expand().is_complete()


def test_scopes_are_per_thread():
    x = Symbol("x")
    expression = (x + 1) ** 64
    seen = []

    def other_thread():
        seen.append(Rational(3, 6))

    with settings(time_limit=0.000001):
        worker = threading.Thread(target=other_thread)
        worker.start()
        worker.join()
        result = expression.expand()
    assert_time_limit(result)
    assert seen == [Rational(1, 2)]


def test_scopes_are_per_async_task():
    x = Symbol("x")
    expression = (x + 1) ** 64

    async def limited():
        with settings(time_limit=0.000001):
            await asyncio.sleep(0)
            result = expression.expand()
        assert_time_limit(result)

    async def unlimited():
        await asyncio.sleep(0)
        return Rational(1, 3)

    async def both():
        return await asyncio.gather(limited(), unlimited())

    assert asyncio.run(both())[1] == Rational(1, 3)


def test_nested_scopes_combine():
    x = Symbol("x")
    expression = (x + 1) ** 64
    with settings(time_limit=0.000001):
        with settings(digits=30):
            result = expression.expand()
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
