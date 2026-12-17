# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Retired instructions for one series expansion per workload (macOS:
`proc_pid_rusage`), in a fresh process per sample after a warm-up, median of
the samples. Workloads are the expansions of SymPy's
`polys/tests/test_ring_series.py::test_rs_series` (BSD licensed).

    python measure_series.py cedar|symrs [samples]

Run each library with its own interpreter. Only the expansion is counted:
building the input is not. SymPy's `n` is exclusive; Cedar's `up_to` is
inclusive, so `n = 10` is `up_to=9` (for the Puiseux item, `n = 2` keeps
exponents below 2, which Cedar writes `up_to=9/5` on its grid of fifteenths).
"""

import ctypes
import os
import statistics
import subprocess
import sys

# name: (expression, variable, SymPy n, Cedar up_to)
WORKLOADS = {
    "sin(a)*cos(a), n=5": ("sin(a)*cos(a)", "a", 5, "4"),
    "(sin(a) - a)*(cos(a**2) + a**4/2), n=10": ("(sin(a) - a)*(cos(a**2) + a**4/2)", "a", 10, "9"),
    "sin(a**2/2 + a/3) + cos(a/5)*sin(a/2)**3, n=5": ("sin(a**2/2 + a/3) + cos(a/5)*sin(a/2)**3", "a", 5, "4"),
    "sin(x**2 + a)*(cos(x**3 - 1) - a - a**2), n=5": ("sin(x**2 + a)*(cos(x**3 - 1) - a - a**2)", "a", 5, "4"),
    "sin(a**2 - a/3 + 2)**5*exp(a**3 - a/2), n=10": ("sin(a**2 - a/3 + 2)**5*exp(a**3 - a/2)", "a", 10, "9"),
    "sin(a + b + c), n=5": ("sin(a + b + c)", "a", 5, "4"),
    "tan(sin(a**2 + 4) + b + c), n=6": ("tan(sin(a**2 + 4) + b + c)", "a", 6, "5"),
    "tan(a**(2/5) + a**(2/3) + a), n=2": ("tan(a**(2/5) + a**(2/3) + a)", "a", 2, "9/5"),
    "exp(x), n=30": ("exp(x)", "x", 30, "29"),
    "1/sin(x), n=12": ("1/sin(x)", "x", 12, "11"),
}


def instructions() -> int:
    libc = ctypes.CDLL(None)
    buffer = ctypes.create_string_buffer(512)
    libc.proc_pid_rusage(ctypes.c_int(os.getpid()), 4, buffer)
    return int.from_bytes(buffer.raw[248:256], "little")


def one(library: str, name: str) -> int:
    text, variable, n, up_to = WORKLOADS[name]
    if library == "cedar":
        from cedar import Expression

        v = Expression.parse(variable)
        Expression.parse("sin(z)").series_expansion(Expression.parse("z"), up_to=Expression.parse("3"))
        e = Expression.parse(text.replace("**", "^"))
        stop = Expression.parse(up_to)
        start = instructions()
        e.series_expansion(v, up_to=stop)
        return instructions() - start
    import symrs

    names = {name: getattr(symrs, name) for name in ("sin", "cos", "tan", "exp", "Rational")}
    for symbol in "abcxz":
        names[symbol] = symrs.Symbol(symbol)
    symrs.series(symrs.sin(names["z"]), names["z"], 0, 4)
    e = eval(text.replace("(2/5)", "Rational(2, 5)").replace("(2/3)", "Rational(2, 3)"), names)
    start = instructions()
    symrs.series(e, names[variable], 0, n)
    return instructions() - start


def main() -> None:
    library = sys.argv[1]
    if len(sys.argv) > 3 and sys.argv[2] == "--one":
        print(one(library, sys.argv[3]))
        return
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    for name in WORKLOADS:
        counts = [
            int(subprocess.run(
                [sys.executable, __file__, library, "--one", name],
                check=True, capture_output=True, text=True,
            ).stdout)
            for _ in range(samples)
        ]
        print(f"{library:6} {name:52} {statistics.median(counts):>14,}")


if __name__ == "__main__":
    main()
