"""Ctrl-C during a long engine call raises `Cancelled` promptly."""

import _thread
import os
import random
import signal
import subprocess
import sys
import time
from contextlib import contextmanager

import pytest

from verin import Cancelled, Rational, _verin


def slow_operands():
    generator = random.Random(7)
    return generator.getrandbits(2_000_000) | 1, generator.getrandbits(2_000_000) | 1


@contextmanager
def interrupt_inside_engine(interrupt, handler=signal.default_int_handler):
    # A noninteractive launcher may have inherited SIGINT ignored. The
    # binding must not change that disposition at import; the test opts in.
    previous = signal.signal(signal.SIGINT, handler)
    try:
        _verin._set_test_interrupt(interrupt)
        try:
            yield
        finally:
            _verin._set_test_interrupt(None)
    finally:
        signal.signal(signal.SIGINT, previous)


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


def test_the_next_call_after_a_cancellation_runs_normally():
    numerator, denominator = slow_operands()
    with pytest.raises(Cancelled), interrupt_inside_engine(_thread.interrupt_main):
        Rational(numerator, denominator)
    assert Rational(2, 4) == Rational(1, 2)
    assert Rational(3, 9) == Rational(1, 3)


def test_custom_signal_handler_exception_is_delivered_once():
    class StopCalculation(Exception):
        pass

    calls = []

    def handler(signum, frame):
        calls.append(signum)
        raise StopCalculation

    numerator, denominator = slow_operands()
    # Import-time work must not keep the default settings' run disconnected
    # from SIGINT. When interrupted, let Python run the application's handler.
    with interrupt_inside_engine(_thread.interrupt_main, handler):
        started = time.perf_counter()
        with pytest.raises(StopCalculation):
            Rational(numerator, denominator)
        assert time.perf_counter() - started < 2
        assert calls == [signal.SIGINT]
        assert Rational(2, 6) == Rational(1, 3)
        assert calls == [signal.SIGINT]


@pytest.mark.skipif(not hasattr(os, "fork"), reason="requires POSIX fork")
def test_the_child_receives_ctrl_c_after_fork():
    # Isolate the fork so the test runner owns neither the child nor its signals.
    subprocess.run(
        [sys.executable, "-c", """
import os
import signal
from verin import Cancelled, Rational, _verin

signal.signal(signal.SIGINT, signal.default_int_handler)
if child := os.fork():
    _, status = os.waitpid(child, 0)
    assert os.waitstatus_to_exitcode(status) == 0, status
else:
    _verin._set_test_interrupt(lambda: os.kill(os.getpid(), signal.SIGINT))
    try:
        Rational(2**60000 - 1, 2**61000 + 1)
    except Cancelled:
        assert Rational(2, 4) == Rational(1, 2)
        os._exit(0)
    raise AssertionError("the child's engine call did not receive Ctrl-C")
"""],
        check=True,
        timeout=8,
    )
