# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""symrs references for the series workloads (`benchmarks/workloads/
sympy-ring-series.json`): retired instructions (macOS `proc_pid_rusage`) of
one expansion, in a fresh process per sample after a warm-up, median of the
samples. Run with symrs's interpreter:

    <symrs>/.venv/bin/python just/measure_series.py [samples]

Each workload is measured both ways symrs offers, `series(e, a, 0, n)` and
`rs_series(e, a, n)`, and the cheaper is the reference. Only the expansion
is counted: building the input is not. The empty region of the same harness
is the floor.
"""

import ctypes
import os
import statistics
import subprocess
import sys

# workload suffix: (expression, SymPy n)
WORKLOADS = {
    "sin(a)*cos(a)": ("sin(a)*cos(a)", 5),
    "(sin(a) - a)*(cos(a**2) + a**4/2)": ("(sin(a) - a)*(cos(a**2) + a**4/2)", 10),
    "sin(a**2/2 + a/3) + cos(a/5)*sin(a/2)**3": ("sin(a**2/2 + a/3) + cos(a/5)*sin(a/2)**3", 5),
    "sin(x**2 + a)*(cos(x**3 - 1) - a - a**2)": ("sin(x**2 + a)*(cos(x**3 - 1) - a - a**2)", 5),
    "sin(a**2 - a/3 + 2)**5*exp(a**3 - a/2)": ("sin(a**2 - a/3 + 2)**5*exp(a**3 - a/2)", 10),
    "sin(a + b + c)": ("sin(a + b + c)", 5),
    "tan(sin(a**2 + 4) + b + c)": ("tan(sin(a**2 + 4) + b + c)", 6),
    "tan(a**(2/5) + a**(2/3) + a)": ("tan(a**(2/5) + a**(2/3) + a)", 2),
    "cos(a**(2/5) + a**(2/3) + a)": ("cos(a**(2/5) + a**(2/3) + a)", 2),
}


def instructions() -> int:
    libc = ctypes.CDLL(None)
    buffer = ctypes.create_string_buffer(512)
    libc.proc_pid_rusage(ctypes.c_int(os.getpid()), 4, buffer)
    return int.from_bytes(buffer.raw[248:256], "little")


def one(method: str, name: str) -> int:
    import symrs
    from symrs.polys.ring_series import rs_series

    names = {name: getattr(symrs, name) for name in ("sin", "cos", "tan", "exp", "Rational")}
    for symbol in "abcxz":
        names[symbol] = symrs.Symbol(symbol)
    z = names["z"]
    symrs.series(symrs.sin(z), z, 0, 4)
    rs_series(symrs.sin(z), z, 4)
    if method == "empty":
        start = instructions()
        return instructions() - start
    text, n = WORKLOADS[name]
    e = eval(text.replace("(2/5)", "Rational(2, 5)").replace("(2/3)", "Rational(2, 3)"), names)
    a = names["a"]
    start = instructions()
    if method == "series":
        symrs.series(e, a, 0, n)
    else:
        rs_series(e, a, n)
    return instructions() - start


def median(method: str, name: str, samples: int) -> int:
    counts = [
        int(subprocess.run(
            [sys.executable, __file__, "--one", method, name],
            check=True, capture_output=True, text=True,
        ).stdout)
        for _ in range(samples)
    ]
    return int(statistics.median(counts))


def main() -> None:
    if len(sys.argv) > 3 and sys.argv[1] == "--one":
        print(one(sys.argv[2], sys.argv[3]))
        return
    samples = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    print(f"floor (empty region) {median('empty', '', samples):,}")
    for name in WORKLOADS:
        by_method = {method: median(method, name, samples) for method in ("series", "rs_series")}
        best = min(by_method, key=by_method.get)
        print(f"{name:48} series {by_method['series']:>14,}  rs_series {by_method['rs_series']:>14,}  reference {by_method[best]:,} ({best})")


if __name__ == "__main__":
    main()
