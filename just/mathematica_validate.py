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
from pathlib import Path

import mathematica_kernel as kernel

CALL = "Expand[(x + y + z + 1)^80]"


def whole_process(repeats: int) -> int | None:
    body = f"Do[ClearSystemCache[]; {CALL};, {{{repeats}}}]; Exit[0];" if repeats else "Exit[0];"
    path = Path("/tmp") / "cedar-mathematica-validate.wl"
    path.write_text(body, encoding="utf-8")
    completed = subprocess.run(
        kernel.low_priority(["/usr/bin/time", "-l", kernel.kernel_path(), "-noprompt", "-script", str(path)]),
        capture_output=True, text=True, check=False,
    )
    match = re.search(r"(\d+)\s+instructions retired", completed.stderr)
    return int(match.group(1)) if match else None


def validate() -> dict:
    session = kernel.Session()
    out = session.run(
        f"floor = Table[cedarOnce[Null, 10][[1, 1]], {{9}}]; "
        f"cedarOnce[{CALL}, 600]; "
        f"single = Table[cedarOnce[{CALL}, 600][[1, 1]] - $cedarFloor[[1]], {{5}}]; "
        f"double = Table[cedarOnce[{CALL}; ClearSystemCache[]; {CALL}, 600][[1, 1]] - $cedarFloor[[1]], {{3}}]; "
        f"quad = Table[cedarOnce[Do[ClearSystemCache[]; {CALL}, {{4}}], 600][[1, 1]] - $cedarFloor[[1]], {{3}}]; "
        'cedarEmit[<|"floor" -> floor, "single" -> single, "double" -> double, "quad" -> quad|>]',
        3600,
    )
    session.close()
    result = out[-1]
    result["call"] = CALL
    starts = [whole_process(0) for _ in range(3)]
    loaded = [whole_process(4) for _ in range(3)]
    result["whole_process_empty"] = starts
    result["whole_process_four_calls"] = loaded
    if all(starts) and all(loaded):
        result["whole_process_per_call"] = (sorted(loaded)[1] - sorted(starts)[1]) / 4
    return result
