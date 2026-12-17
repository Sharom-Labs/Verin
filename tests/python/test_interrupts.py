"""Ctrl-C during a long engine call raises `Cancelled` promptly."""

import _thread
import os
import random
import signal
import sys
import time
from contextlib import contextmanager

import pytest

from cedar import Cancelled, Rational, _cedar
from cedar.errors import LimitReached


def slow_operands():
    generator = random.Random(7)
    return generator.getrandbits(2_000_000) | 1, generator.getrandbits(2_000_000) | 1


@contextmanager
def interrupt_inside_engine(interrupt):
    _cedar._set_test_interrupt(interrupt)
    try:
        yield
    finally:
        _cedar._set_test_interrupt(None)


@pytest.mark.parametrize(
    "interrupt",
    [
        _thread.interrupt_main,
        pytest.param(
            lambda: os.kill(os.getpid(), signal.SIGINT),
            marks=pytest.mark.skipif(sys.platform == "win32", reason="no SIGINT by kill"),
        ),
    ],
    ids=["interrupt_main", "kill"],
)
def test_ctrl_c_cancels_a_long_call_promptly(interrupt):
    numerator, denominator = slow_operands()
    with pytest.raises(Cancelled) as raised, interrupt_inside_engine(interrupt):
        started = time.perf_counter()
        Rational(numerator, denominator)
    assert time.perf_counter() - started < 2
    error = raised.value
    assert isinstance(error, KeyboardInterrupt)
    assert isinstance(error, LimitReached)


def test_the_next_call_after_a_cancellation_runs_normally():
    numerator, denominator = slow_operands()
    with pytest.raises(Cancelled), interrupt_inside_engine(_thread.interrupt_main):
        Rational(numerator, denominator)
    assert Rational(2, 4) == Rational(1, 2)
    assert Rational(3, 9) == Rational(1, 3)
