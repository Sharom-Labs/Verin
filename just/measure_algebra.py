# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Retired instructions for one call of each algebra workload (macOS:
`proc_pid_rusage`), in a fresh process per sample after a warm-up on small
inputs, median of the samples.

    python measure_algebra.py cedar|symrs [samples]

Run Cedar from a release build with `CEDAR_CACHE=off`; run symrs with its own
interpreter. Only the operation call is counted: building the input is not.
"""

import ctypes
import os
import statistics
import subprocess
import sys

WORKLOADS = {
    "expand((x + y + 1)**10)": ("(x + y + 1)**10", "expand"),
    "factor(degree-20 product, expanded)": (
        "((x**2 + 1)*(x**3 - 2)*(x**5 + 3*x + 1)*(x**4 + 3*x + 7)*(x**6 - x**2 + 5))",
        "expand_then_factor",
    ),
    "factor(product of (x + k), k = 1..20, expanded)": (
        "product_linear",
        "expand_then_factor",
    ),
    "cancel(univariate, degree 12 over degree 9)": (
        "((x + 1)**5*(x - 2)**4*(x**3 + x + 1))/((x + 1)**2*(x - 2)**3*(x**4 + 2))",
        "expand_parts_then_cancel",
    ),
    "cancel(bivariate)": (
        "((x + y)**4*(x - 2*y)**2*(y + 3))/((x + y)**2*(x - 2*y)*(y**2 - 9))",
        "expand_parts_then_cancel",
    ),
    "factor((x + y + z)**6 - 1, expanded)": ("(x + y + z)**6 - 1", "expand_then_factor"),
    "factor((x + y + z)**10 - 1, expanded)": ("(x + y + z)**10 - 1", "expand_then_factor"),
    "factor((x*y + z)**6 - 1, expanded)": ("(x*y + z)**6 - 1", "expand_then_factor"),
    "factor((x*y + y*z + z*x)**4 - 1, expanded)": (
        "(x*y + y*z + z*x)**4 - 1",
        "expand_then_factor",
    ),
    "factor(x**2 - y**2)": ("x**2 - y**2", "expand_then_factor"),
    "factor(product of three sparse trivariates, expanded)": (
        "(3*x**3*y + 2*x*z**2 - y**2*z + 5*x - 7)"
        "*(x**2*z**3 - 4*x*y**2 + y*z + 2)"
        "*(2*x*y**3 - x*z + 3*z**2 - y + 1)",
        "expand_then_factor",
    ),
    "gcd(G**2*A, G**2*B), trivariate, expanded": (
        "(x**4*y + 3*x**2*z**3 - 2*y**3*z + x*y*z - 5)**2*(x**3 - y*z**2 + 7*x*y + 1)"
        "|(x**4*y + 3*x**2*z**3 - 2*y**3*z + x*y*z - 5)**2*(2*x*y**2 - z**3 + x*z + 4)",
        "expand_parts_then_gcd",
    ),
}


def instructions() -> int:
    libc = ctypes.CDLL(None)
    buffer = ctypes.create_string_buffer(512)
    libc.proc_pid_rusage(ctypes.c_int(os.getpid()), 4, buffer)
    return int.from_bytes(buffer.raw[248:256], "little")


def one(library: str, name: str) -> int:
    if library == "cedar":
        from cedar import Symbol, gcd
    else:
        from symrs import Symbol, gcd
    x, y, z = Symbol("x"), Symbol("y"), Symbol("z")
    names = {"x": x, "y": y, "z": z}
    # Warm up each operation on a small input first, so lazy imports and
    # first-use setup are not counted: CAS work only.
    ((x + 2) ** 2).expand()
    (x**2 - 4).factor()
    (x * y**2 - 4 * x).factor()
    ((x**2 - 4) / (x - 2)).cancel()
    ((x * y - y) / (x * y)).cancel()
    gcd(x * y - y, x * z - z)
    source, mode = WORKLOADS[name]
    if source == "product_linear":
        value = 1
        for k in range(1, 21):
            value = value * (x + k)
    else:
        value = eval(source.split("|")[0], names)
    if mode == "expand":
        start = instructions()
        value.expand()
        return instructions() - start
    if mode == "expand_then_factor":
        value = value.expand()
        start = instructions()
        value.factor()
        return instructions() - start
    if mode == "expand_parts_then_gcd":
        left, right = (eval(part, names).expand() for part in source.split("|"))
        start = instructions()
        gcd(left, right)
        return instructions() - start
    # A quotient of separately expanded numerator and denominator.
    numerator, denominator = source.split(")/(")
    top = eval(numerator + ")", names).expand()
    bottom = eval("(" + denominator, names).expand()
    value = top / bottom
    start = instructions()
    value.cancel()
    return instructions() - start


def main() -> None:
    library = sys.argv[1]
    if len(sys.argv) > 3 and sys.argv[2] == "--one":
        print(one(library, sys.argv[3]))
        return
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 7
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
