"""Instructions per call on each Python call path (run by `python.py
measure` inside .venv, after a release build). Reads the process's retired
instruction count from the operating system: macOS on Apple Silicon only.

Compares the generic entry point `_verin.call` with the fixed native fast
paths doing the same engine work (`str(e)` against `to_text`), and shows the
floors: a native method that does not enter the engine (`==`), and one that
enters it for a trivial lookup (`hash`).
"""

import ctypes
import statistics
import sys

from verin import Symbol, _verin

CALLS = 20_000
ROUNDS = 15
# Byte offset of `ri_instructions` in `struct rusage_info_v4`.
INSTRUCTIONS_OFFSET = 248
RUSAGE_INFO_V4 = 4

if sys.platform != "darwin":
    sys.exit("instruction counts are read with proc_pid_rusage: macOS only")

libc = ctypes.CDLL(None)
buffer = ctypes.create_string_buffer(512)
pid = ctypes.c_int(__import__("os").getpid())


def instructions() -> int:
    if libc.proc_pid_rusage(pid, RUSAGE_INFO_V4, buffer) != 0:
        raise OSError("proc_pid_rusage failed")
    return int.from_bytes(buffer.raw[INSTRUCTIONS_OFFSET : INSTRUCTIONS_OFFSET + 8], "little")


def measure(statement: str, names: dict) -> float:
    code = compile(f"for _ in range({CALLS}):\n    {statement}\n", "<measure>", "exec")
    exec(compile(f"for _ in range({CALLS // 10}):\n    {statement}\n", "<warm>", "exec"), names)
    samples = []
    for _ in range(ROUNDS):
        start = instructions()
        exec(code, names)
        samples.append((instructions() - start) / CALLS)
    return statistics.median(samples)


def main() -> None:
    x, y = Symbol("x"), Symbol("y")
    s = x + y
    names = {"x": x, "y": y, "s": s, "_verin": _verin}
    loop = measure("pass", names)
    rows = [
        ("x == y (native, no engine call)", "x == y"),
        ("hash(x) (native, trivial engine call)", "hash(x)"),
        ("x + y (fixed fast path)", "x + y"),
        ("x + 1 (fixed fast path, int operand)", "x + 1"),
        ("_verin.call('simplify', x) (generic)", "_verin.call('simplify', x)"),
        ("x.simplify() (generated method, generic)", "x.simplify()"),
        ("str(s) (fixed fast path)", "str(s)"),
        ("_verin.call('to_text', s, None) (generic)", "_verin.call('to_text', s, None)"),
        ("s.to_text() (generated method, generic)", "s.to_text()"),
    ]
    print(f"instructions per call (median of {ROUNDS} rounds of {CALLS}; loop {loop:.0f} subtracted)")
    for label, statement in rows:
        print(f"  {measure(statement, names) - loop:>8,.0f}  {label}")


if __name__ == "__main__":
    main()
