"""Ctrl-C during a long engine call.

Python runs signal handlers on the main thread between bytecodes, so while
the main thread is inside the engine a SIGINT would wait for the call to
finish. Python also writes each signal's number to its wakeup file
descriptor, straight from the signal handler; a watcher thread reads it and
tells the engine to stop. The call then raises ``Cancelled``, which is also
a ``KeyboardInterrupt``. Python's own SIGINT handler still runs as usual.

A wakeup descriptor that was already set (by asyncio, for example) keeps
receiving every byte. Code that later replaces the descriptor turns this
off until the next ``install()``.
"""

import os
import signal
import socket
import threading

from verin import _verin

_watcher: tuple[socket.socket, socket.socket, int] | None = None


def install() -> None:
    """Starts the watcher, once, if called on the main thread."""
    global _watcher
    if _watcher is not None or threading.current_thread() is not threading.main_thread():
        return
    reader, writer = socket.socketpair()
    writer.setblocking(False)
    try:
        previous = signal.set_wakeup_fd(writer.fileno(), warn_on_full_buffer=False)
    except (ValueError, OSError):
        reader.close()
        writer.close()
        return
    _verin._mark_main_thread()
    _watcher = (reader, writer, previous)
    threading.Thread(
        target=_watch, args=(reader, writer, previous), name="verin-interrupts", daemon=True
    ).start()


def _after_fork() -> None:
    # Only the forking thread survived. The inherited sockets still lead to
    # the parent's watcher, so do not deliver the child's signals to them.
    global _watcher
    if _watcher is None:
        return
    reader, writer, previous = _watcher
    _watcher = None
    current = signal.set_wakeup_fd(-1)
    owned = current == writer.fileno()
    reader.close()
    writer.close()
    signal.set_wakeup_fd(previous if owned else current, warn_on_full_buffer=False)
    _verin._reset_interrupt_after_fork()
    if owned:
        install()


if hasattr(os, "register_at_fork"):
    os.register_at_fork(after_in_child=_after_fork)


def _watch(reader: socket.socket, writer: socket.socket, previous: int) -> None:
    # `writer` is kept referenced here so its descriptor stays open.
    while True:
        try:
            received = reader.recv(512)
        except OSError:
            return
        if not received:
            return
        if signal.SIGINT in received:
            _verin._interrupt()
        if previous != -1:
            try:
                os.write(previous, received)
            except OSError:
                pass
