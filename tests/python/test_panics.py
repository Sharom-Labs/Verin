"""A panic in the engine (a bug in Cedar) becomes `InternalError`, with
its message, and prints nothing."""

import pytest

from cedar import Integer, InternalError, _cedar


def test_a_panic_becomes_internal_error_silently(capfd):
    with pytest.raises(InternalError) as raised:
        _cedar._panic("deliberate test panic")
    message = str(raised.value)
    assert "deliberate test panic" in message
    assert "please report it" in message
    assert capfd.readouterr().err == ""


def test_the_engine_works_after_a_panic():
    with pytest.raises(InternalError):
        _cedar._panic("another")
    assert _cedar.call("simplify", 1) == Integer(1)
