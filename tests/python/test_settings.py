"""`with settings(...)`: scopes per thread and async task, and limits."""

import asyncio
import random
import threading
from datetime import timedelta

import pytest

from cedar import Rational, Settings, TimeLimitReached, UnknownName, settings
from cedar.errors import LimitReached


def slow_operands(bits=2_000_000):
    """Two coprime-looking odd integers whose gcd (reducing the fraction)
    takes far longer than any limit used here."""
    generator = random.Random(bits)
    return generator.getrandbits(bits) | 1, generator.getrandbits(bits) | 1


def test_settings_are_immutable_values_with_a_readable_repr():
    precise = settings(digits=50, time_limit=2)
    assert isinstance(precise, Settings)
    assert repr(precise) == "settings(digits=50, time_limit=2)"


def test_a_time_limit_raises_time_limit_reached():
    numerator, denominator = slow_operands()
    with pytest.raises(TimeLimitReached) as raised:
        with settings(time_limit=0.02):
            Rational(numerator, denominator)
    error = raised.value
    assert isinstance(error, LimitReached)
    assert isinstance(error, TimeoutError)
    assert "time_limit" in str(error)


def test_a_time_limit_ends_with_its_block():
    numerator, denominator = slow_operands(4_000)
    with settings(time_limit=timedelta(seconds=10)):
        pass
    assert Rational(numerator, denominator) is not None


def test_scopes_are_per_thread():
    numerator, denominator = slow_operands()
    seen = []

    def other_thread():
        seen.append(Rational(3, 6))

    with pytest.raises(TimeLimitReached):
        with settings(time_limit=0.02):
            worker = threading.Thread(target=other_thread)
            worker.start()
            worker.join()
            Rational(numerator, denominator)
    assert seen == [Rational(1, 2)]


def test_scopes_are_per_async_task():
    numerator, denominator = slow_operands()

    async def limited():
        with settings(time_limit=0.02):
            await asyncio.sleep(0.01)
            with pytest.raises(TimeLimitReached):
                Rational(numerator, denominator)

    async def unlimited():
        await asyncio.sleep(0)
        return Rational(1, 3)

    async def both():
        return await asyncio.gather(limited(), unlimited())

    assert asyncio.run(both())[1] == Rational(1, 3)


def test_nested_scopes_combine():
    numerator, denominator = slow_operands()
    with settings(time_limit=0.02):
        with settings(digits=30):
            with pytest.raises(TimeLimitReached):
                Rational(numerator, denominator)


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
