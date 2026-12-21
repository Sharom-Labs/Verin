"""Small Python calls; run from the repository root with a release extension."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path.cwd() / "just"))
from measure_python_calls import instructions, measure
from verin import Expression, Integer, Symbol, Workspace, _verin, sqrt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation")
    args = parser.parse_args()
    x, y = Symbol("x"), Symbol("y")
    two, seven = Integer(2), Integer(7)
    s, m, p, r = x + y, x * y, (x + y) * (x + 1), sqrt(two)
    mapping = {x: seven}
    expanded = x*x + x*y + x + y
    interval = Expression.parse(
        "Interval(101904826760412361/72057594037927936, "
        "407619307041649445/288230376151711744, false, false)"
    )
    rows = {
        "loop": ("pass", None),
        "workspace": ("Workspace()", None),
        "integer": ("Integer(7)", seven),
        "symbol": ('Symbol("x")', x),
        "construct": ("sqrt(two)", r),
        "add": ("x+y", s),
        "mul": ("x*y", m),
        "expand": ("p.expand()", expanded),
        "expand_observed": ("p.expand().evaluate()", expanded),
        "subs": ("s.substitute(mapping)", y + seven),
        "numeric": ("r.numeric(digits=15)", None),
        "print": ("str(s)", "x + y"),
        "generic_print": ('_verin.call("to_text", s, None)', "x + y"),
        "lookup": ("hash(x)", hash(x)),
        "no_entry": ("x == y", False),
    }
    if args.operation == "expand_varying":
        # A fresh workspace/process per run: a warm repeat would be memoized.
        count = 10_000
        before = instructions()
        for k in range(1, count + 1):
            last = ((x + k) * (y + k)).expand().evaluate()
        after = instructions()
        assert last == x*y + count*x + count*y + count*count
        print((after - before) / count)
        return
    expr, expect = rows[args.operation]
    names = {**globals(), **locals()}
    if expect is not None:
        assert eval(expr, names) == expect, expr
    if args.operation == "numeric":
        assert r.numeric(digits=15).enclosure == interval
    print(measure(expr, names))


if __name__ == "__main__":
    main()
