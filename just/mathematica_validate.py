"""Checks of the Mathematica measurement itself (`just bench-mathematica
validate`):

1. Floor: the in-kernel counter reads around `AbsoluteTiming[Null]`.
2. Linearity: k back-to-back calls in one measured region cost k times one.
3. Whole process against in-kernel: `/usr/bin/time -l` (macOS) on a kernel
   running the call K times, minus the same script with the call removed,
   divided by K, against the in-kernel per-call count. Kernel startup is
   about 13 billion instructions and varies by a few hundred million, so
   the call is chosen heavy enough to stand above that.
4. A/A: the spread of repeated identical calls in one kernel.
"""

import re
import subprocess
import tempfile
from pathlib import Path

import mathematica_kernel as kernel

CALL = "Expand[(x + y + z + 1)^80]"


def whole_process(repeats: int) -> int | None:
    body = f"Do[ClearSystemCache[]; {CALL};, {{{repeats}}}]; Exit[0];" if repeats else "Exit[0];"
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "validation.wl"
        path.write_text(body, encoding="utf-8")
        # Keep the kernel path out of the timing parent's command line. The
        # process governor identifies kernels by their command line; only the
        # exec'd kernel (not the timing parent) receives the exemption.
        launch = Path(directory) / "launch"
        launch.write_text('exec nice -n 10 env GOVERNOR_EXEMPT=1 "$WOLFRAM_KERNEL" -noprompt -script "$1"\n',
                          encoding="utf-8")
        with kernel.measurement():
            completed = subprocess.run(
                ["/usr/bin/time", "-l", "/bin/sh", str(launch), str(path)],
                env=dict(kernel.bench_environment(), WOLFRAM_KERNEL=kernel.kernel_path()),
                capture_output=True, text=True, check=True, timeout=900,
            )
    match = re.search(r"(\d+)\s+instructions retired", completed.stderr)
    return int(match.group(1)) if match else None


def validate() -> dict:
    with kernel.measurement(), kernel.Session() as session:
        out = session.run(
            f"floor = Table[verinOnce[Null, 10][[1, 1]], {{9}}]; "
            f"verinOnce[{CALL}, 600]; "
            f"single = Table[verinOnce[{CALL}, 600][[1, 1]] - $verinFloor[[1]], {{5}}]; "
            f"double = Table[verinOnce[{CALL}; ClearSystemCache[]; {CALL}, 600][[1, 1]] - $verinFloor[[1]], {{3}}]; "
            f"quad = Table[verinOnce[Do[ClearSystemCache[]; {CALL}, {{4}}], 600][[1, 1]] - $verinFloor[[1]], {{3}}]; "
            'verinEmit[<|"floor" -> floor, "single" -> single, "double" -> double, "quad" -> quad|>]',
            3600,
        )
    result = out[-1]
    result["call"] = CALL
    starts = [whole_process(0) for _ in range(3)]
    loaded = [whole_process(4) for _ in range(3)]
    result["whole_process_empty"] = starts
    result["whole_process_four_calls"] = loaded
    if all(starts) and all(loaded):
        result["whole_process_per_call"] = (sorted(loaded)[1] - sorted(starts)[1]) / 4
    return result
