"""Python functions the engine calls: their exceptions and Ctrl-C."""

import subprocess
import sys

import pytest

from verin import Cancelled, Expression, InvalidArgument
from verin.errors import VerinError

SOURCE = "sin(x)^2 + cos(x)^2 + tan(x)"


class Unrelated(Exception):
    pass


def through_cost(expression, callback):
    return expression.simplify(strategy="search", cost=callback)


def through_method(expression, callback):
    return expression.simplify(method="custom", method_custom={"mine": callback})


@pytest.fixture(params=[through_cost, through_method])
def call(request):
    return request.param


@pytest.mark.parametrize("exception", [Unrelated("mine"), ValueError("mine"), SystemExit(3)])
def test_the_exception_of_a_callback_comes_through(call, exception):
    def callback(form):
        raise exception

    with pytest.raises(type(exception)) as raised:
        call(Expression.parse(SOURCE), callback)
    assert raised.value is exception
    assert not isinstance(raised.value, VerinError)
    # The next call is not affected.
    assert Expression.parse("sin(x)^2 + cos(x)^2").simplify() == 1


def test_an_interrupt_inside_a_callback_is_an_interrupt(call):
    def callback(form):
        raise KeyboardInterrupt

    with pytest.raises(Cancelled) as raised:
        call(Expression.parse(SOURCE), callback)
    assert isinstance(raised.value.__cause__, KeyboardInterrupt)


def test_a_wrong_answer_is_still_an_invalid_argument():
    with pytest.raises(InvalidArgument, match="nonnegative integer"):
        through_cost(Expression.parse(SOURCE), lambda form: -1)
    with pytest.raises(InvalidArgument, match="expression or None"):
        through_method(Expression.parse(SOURCE), lambda form: 3)


@pytest.mark.skipif(sys.platform == "win32", reason="no SIGINT by interrupt_main in a child")
@pytest.mark.parametrize("handled", [False, True])
def test_ctrl_c_during_nested_calls_stops_the_outer_call_only(handled):
    # In a child process, so that a lost interrupt cannot reach other tests.
    script = f"""
import _thread, signal
from verin import Cancelled, Expression
signal.signal(signal.SIGINT, signal.default_int_handler)
expression = Expression.parse({SOURCE!r})
calls = 0
def cost(form):
    global calls
    calls += 1
    size = form.simplify().operation_count()
    if calls == 2:
        try:
            _thread.interrupt_main()
            for _ in range(1000000):
                pass
        except KeyboardInterrupt:
            if not {handled}:
                raise
    return int(size)
try:
    expression.simplify(strategy="search", cost=cost)
except Cancelled:
    print("cancelled")
for _ in range(20):
    assert Expression.parse("sin(x)^2 + cos(x)^2").simplify() == 1
print("done")
"""
    run = subprocess.run([sys.executable, "-c", script], capture_output=True, text=True, timeout=120)
    assert run.stdout.split() == ["cancelled", "done"], run.stderr


def test_callbacks_can_reenter_on_the_callers_thread_and_context(call):
    from contextvars import ContextVar
    from threading import get_ident

    caller = get_ident()
    active = ContextVar("active")
    active.set("inside")
    seen = []

    def callback(form):
        assert get_ident() == caller
        assert active.get() == "inside"
        assert Expression.parse("sin(" * 300 + "x" + ")" * 300).operation_count() == 300
        seen.append(form)
        if call is through_cost:
            return int(form.operation_count())

    call(Expression.parse(SOURCE), callback)
    assert seen
