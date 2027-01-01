"""Ctrl-C during a long engine call.

Python runs signal handlers on the main thread between bytecodes, so while
the main thread is inside the engine a SIGINT would wait for the call to
finish. Python also writes each signal's number to its wakeup file
descriptor, straight from the signal handler; a watcher thread waits for it, and
reading it tells the engine to stop. The call then raises ``Cancelled``, which is also
a ``KeyboardInterrupt``. Python's own SIGINT handler still runs as usual.

A wakeup descriptor that was already set (by asyncio, for example) keeps
receiving every byte. Code that later replaces the descriptor turns this
off until the next ``install()``.
"""

import os
import selectors
import signal
import threading

from verin import _verin

# The reading and the writing end, and the descriptor that was set before.
_wakeup: tuple[int, int, int] | None = None


def install() -> None:
    """Starts the watcher, once, if called on the main thread."""
    global _wakeup
    if _wakeup is not None or threading.current_thread() is not threading.main_thread():
        return
    reader, writer = _verin._open_wakeup(_forward)
    try:
        previous = signal.set_wakeup_fd(writer, warn_on_full_buffer=False)
    except (ValueError, OSError):
        _verin._close_wakeup()
        return
    _verin._mark_main_thread()
    _wakeup = (reader, writer, previous)
    threading.Thread(target=_watch, args=(reader,), name="verin-interrupts", daemon=True).start()


def _forward(received: bytes) -> None:
    if _wakeup is not None and _wakeup[2] != -1:
        try:
            os.write(_wakeup[2], received)
        except OSError:
            pass


def _after_fork() -> None:
    # Only the forking thread survived. The inherited sockets still lead to
    # the parent's watcher, so do not deliver the child's signals to them.
    global _wakeup
    if _wakeup is None:
        return
    _, writer, previous = _wakeup
    _wakeup = None
    current = signal.set_wakeup_fd(-1)
    owned = current == writer
    _verin._close_wakeup()
    signal.set_wakeup_fd(previous if owned else current, warn_on_full_buffer=False)
    _verin._reset_interrupt_after_fork()
    if owned:
        install()


if hasattr(os, "register_at_fork"):
    os.register_at_fork(after_in_child=_after_fork)


def _watch(reader: int) -> None:
    with selectors.DefaultSelector() as selector:
        selector.register(reader, selectors.EVENT_READ)
        while True:
            selector.select()
            _verin._read_signals()
