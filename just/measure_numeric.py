"""Paired retired-instruction counts for the ordinary-precision numbers table.

Run with an interpreter that has mpmath 1.3.0 locally available. Each build
path is a directory containing an already built ``verin`` Python package.
"""

from operator import add, mul, truediv


FLOATS = {"add": add, "mul": mul, "div": truediv}
FLOAT_INPUTS = ("1.2345678901234567", "-0.7654321098765432")
TREE_INPUTS = ("1.25", "0.375", "1.125", "0.875", "1.875", "0.125", "1.5")
EXACT = ("5/4", "5/4+3/8*I")
INVERSE = ("3/8", "3/8+5/8*I")
ROWS = {"pi": "pi", "E": "E", "log2": "log(2)"}
for name in ("exp", "sqrt", "log", "power", "sin", "cos", "tan", "sinh", "cosh", "tanh",
             "asin", "acos", "atan", "asinh", "acosh", "atanh"):
    if name.startswith("a"):
        function = ("ar" if name.endswith("h") else "arc") + name[1:]
    else:
        function = name
    for i, region in enumerate(("r", "c")):
        operand = (INVERSE if name in ("asin", "acos", "atanh") else EXACT)[i]
        ROWS[f"{name}-{region}"] = (
            f"({operand})^({INVERSE[i]})" if name == "power" else f"{function}({operand})"
        )
ROWS["atan2"] = "arctan(x=-5/4, y=3/8)"
ROWS["tree"] = ("exp(5/4)*sin(3/8) + log(9/8)*cos(7/8) "
                "+ arctan(15/8)*sinh(1/8) + sqrt(3/2)*tanh(5/4)")


def prepare(reference, key, precision, Expression, Float):
    if not reference:
        if key in FLOATS:
            return FLOATS[key], tuple(Float(s, bits=53, read_as="printed") for s in FLOAT_INPUTS), {}
        return Expression.parse(ROWS[key]).numeric, (), (
            {} if precision == "default" else {"digits": int(precision)}
        )

    try:
        import mpmath
    except ModuleNotFoundError as error:
        raise SystemExit("Make mpmath 1.3.0 available locally to the benchmark interpreter") from error

    if mpmath.__version__ != "1.3.0":
        raise SystemExit("The comparison requires an existing local install of mpmath 1.3.0")
    mp = mpmath.mp
    if precision == "default":
        mp.prec = 53
    else:
        mp.dps = int(precision)
    if key in FLOATS:
        return FLOATS[key], tuple(map(mp.mpf, FLOAT_INPUTS)), {}
    if key == "tree":
        def tree(a, b, c, d, e, f, g):
            return (mp.exp(a) * mp.sin(b) + mp.log(c) * mp.cos(d)
                    + mp.atan(e) * mp.sinh(f) + mp.sqrt(g) * mp.tanh(a))
        return tree, tuple(map(mp.mpf, TREE_INPUTS)), {}
    a, b, d = map(mp.mpf, ("1.25", "0.375", "0.625"))
    if key in ("pi", "E"):
        return mp.mpf, (mp.pi if key == "pi" else mp.e,), {}
    if key == "log2":
        return mp.log, (mp.mpf(2),), {}
    if key == "atan2":
        return mp.atan2, (b, -a), {}
    name, _, region = key.partition("-")
    if name in ("asin", "acos", "atanh"):
        return getattr(mp, name), (mp.mpc(b, d) if region == "c" else b,), {}
    if name == "power":
        return mp.power, (mp.mpc(a, b), mp.mpc(b, d)) if region == "c" else (a, b), {}
    return getattr(mp, name), (mp.mpc(a, b) if region == "c" else a,), {}


def page_in_extension():
    """Touch the extension's loaded segments without calling the engine."""
    import ctypes as c
    import os

    from verin import _verin

    dylib = os.path.realpath(_verin.__file__)
    lib = c.CDLL(None)
    image_count = lib._dyld_image_count
    image_count.argtypes = ()
    image_count.restype = c.c_uint32
    name = lib._dyld_get_image_name
    name.argtypes = (c.c_uint32,)
    name.restype = c.c_char_p
    header = lib._dyld_get_image_header
    header.argtypes = (c.c_uint32,)
    header.restype = c.c_void_p
    segment = lib.getsegmentdata
    segment.argtypes = (c.c_void_p, c.c_char_p, c.POINTER(c.c_size_t))
    segment.restype = c.POINTER(c.c_uint8)
    page_size = os.sysconf("SC_PAGE_SIZE")
    for index in range(image_count()):
        path = name(index)
        if path is not None and os.path.realpath(os.fsdecode(path)) == dylib:
            for key in (b"__TEXT", b"__DATA_CONST", b"__DATA"):
                size = c.c_size_t()
                data = segment(header(index), key, c.byref(size))
                if data:
                    for offset in range(0, size.value, page_size):
                        _ = data[offset]
                    if size.value:
                        _ = data[size.value - 1]
            return
    raise RuntimeError(f"Cannot find the loaded extension: {dylib}")


def worker(engine, key, precision, timing, pages):
    import json
    from statistics import median

    from verin import Expression, Float

    from measure_python_calls import instructions

    function, args, kwargs = prepare(engine == "mpmath", key, precision, Expression, Float)

    def call():
        return function(*args, **kwargs)

    if pages == "ready" and engine != "mpmath":
        page_in_extension()
    if timing == "repeated":
        for _ in range(16):
            call()
    counts = []
    for _ in range(25 if timing == "repeated" else 1):
        start = instructions()
        result = call()
        counts.append(instructions() - start)
        del result
    print(json.dumps(median(counts)))


def main(argv):
    import argparse
    import json
    import os
    import subprocess
    import sys
    from pathlib import Path
    from statistics import median

    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("baseline", "same-profile", "current"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--row", action="append", choices=[*ROWS, *FLOATS])
    parser.add_argument("--precision", choices=("default", "53", "1000"), action="append")
    parser.add_argument("--repeated-float", action="store_true", help="measure the 53-bit Float rows after warm-up")
    parser.add_argument("--page-ready", action="store_true", help="touch extension pages but not engine caches")
    args = parser.parse_args(argv)
    if sys.platform != "darwin" or args.samples < 1:
        parser.error("macOS retired-instruction counters and a positive sample count are required")
    builds = {"baseline": args.baseline, "o0": args.same_profile, "om": args.current,
              "mpmath": args.current}
    for root in set(builds.values()):
        if not (root / "verin" / "__init__.py").is_file():
            parser.error(f"{root} must contain a built verin package")
    script = str(Path(__file__).resolve())
    keys = args.row or ([*FLOATS] if args.repeated_float else [*ROWS, *FLOATS])
    timing = "repeated" if args.repeated_float else "cold"
    if args.page_ready and args.repeated_float:
        parser.error("--page-ready is a diagnostic for first-call measurements")
    if args.repeated_float and any(key not in FLOATS for key in keys):
        parser.error("--repeated-float only measures add, mul, and div")
    cases = [
        (key, precision)
        for key in keys
        for precision in args.precision or (['default'] if key in FLOATS else ['default', '53', '1000'])
        if key not in FLOATS or precision == 'default'
    ]
    if not cases:
        parser.error("the selected rows have no measurements at the selected precision")
    pages = "ready" if args.page_ready else "demand"
    for key, precision in cases:
        counts = {mode: [] for mode in builds}
        modes = list(builds)
        for index in range(args.samples):
            offset = index % len(modes)
            for mode in modes[offset:] + modes[:offset]:
                paths = [str(builds[mode].resolve())]
                if inherited := os.environ.get("PYTHONPATH"):
                    paths.append(inherited)
                env = {**os.environ, "PYTHONPATH": os.pathsep.join(paths), "VERIN_CACHE": "off"}
                result = subprocess.check_output(
                    [sys.executable, script, "--worker", mode, key, precision, timing, pages], env=env,
                )
                counts[mode].append(json.loads(result))
        print(json.dumps([key, precision, {m: [median(xs), xs] for m, xs in counts.items()}]),
              flush=True)


if __name__ == "__main__":
    import sys

    if sys.argv[1:2] == ["--worker"]:
        worker(*sys.argv[2:])
    else:
        main(sys.argv[1:])
