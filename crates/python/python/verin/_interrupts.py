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

_installed = False


def install() -> None:
    """Starts the watcher, once, if called on the main thread."""
    global _installed
    if _installed or threading.current_thread() is not threading.main_thread():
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
    _installed = True
    threading.Thread(
        target=_watch, args=(reader, writer, previous), name="verin-interrupts", daemon=True
    ).start()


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
