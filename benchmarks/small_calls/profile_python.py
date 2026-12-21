"""Measure Python binding stages, or loop for macOS `sample`.

Run from the repository root with a release package on PYTHONPATH and
VERIN_CACHE=off. Native entry points here are diagnostics, not public API.
"""

import argparse
import ctypes
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path.cwd() / "just"))
from measure_python_calls import measure
from verin import Integer, StaleExpression, Symbol, UnknownName, Workspace, _verin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args()
    if args.sample:
        # Bound the working set without warming the operation's result cache.
        for _ in range(200):
            with Workspace():
                x, y = Symbol("x"), Symbol("y")
                for k in range(1, 5000):
                    last = ((x + k) * (y + k)).expand().evaluate()
                assert last == x * y + 4999 * x + 4999 * y + 4999**2
        return

    x, y = Symbol("x"), Symbol("y")
    one = Integer(1)
    a, b = x + one, y + one
    product = a * b
    pending = product.expand()
    bound = product.expand
    publish = getattr(_verin, "_defer_unary", _verin._defer)
    assert pending.evaluate() == x * y + x + y + one
    assert publish("expand", product).evaluate() == pending.evaluate()

    def unknown():
        try:
            _verin.call("exppand", product)
        except UnknownName:
            return
        raise AssertionError("expected UnknownName")

    def stale_call():
        try:
            stale.expand()
        except StaleExpression:
            return
        raise AssertionError("expected StaleExpression")

    def report(statement):
        print(f"{statement}\t{measure(statement, namespace):.1f}", flush=True)

    namespace = {**globals(), **locals()}
    for row in (
        "pass", "x + 1", "x + one", "a * b", "product.expand",
        "bound()", "product.expand()", 'publish("expand", product)',
        "pending.evaluate()", "product.evaluate()", "Workspace()",
    ):
        report(row)

    with Workspace() as workspace:
        stale = Symbol("old")
    workspace.restart()
    report("stale_call()")
    report("unknown()")

    # A control for GIL handoff, not an isolated PyO3 measurement. Both
    # ctypes call paths invoke the same C function; only PyDLL keeps the GIL.
    held = ctypes.PyDLL(None).getpid
    released = ctypes.CDLL(None).getpid
    for entry in (held, released):
        entry.argtypes = []
        entry.restype = ctypes.c_int
        assert entry() == os.getpid()
    namespace.update(gil_held=held, gil_released=released)
    report("gil_held()")
    report("gil_released()")


if __name__ == "__main__":
    main()
