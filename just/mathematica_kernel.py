"""Running the Wolfram kernel for `just bench-mathematica`.

Every measurement happens inside the kernel: the kernel reads its own
process-wide retired-instruction and cycle counters (macOS
`proc_pid_rusage`, all threads) through `ForeignFunctionLoad` around each
measured call, so kernel startup and package loading are never counted.
Each measured call runs after `ClearSystemCache[]`, after one unmeasured
warm-up call of the same operation, under `TimeConstrained`. The floor (two
counter reads around `AbsoluteTiming[Null]`) is subtracted.

The kernel prints one `@@`-prefixed JSON line per measured item.
"""

import json
import os
import platform
import shutil
import subprocess
import sys
import time
from pathlib import Path

DEFAULT_KERNELS = [
    "/Applications/Wolfram Engine.app/Contents/MacOS/WolframKernel",
    "/Applications/Mathematica.app/Contents/MacOS/WolframKernel",
    "/Applications/Wolfram.app/Contents/MacOS/WolframKernel",
]

# Counters: proc_pid_rusage(pid, RUSAGE_INFO_V4) fills rusage_info_v4, whose
# ri_instructions and ri_cycles are the 32nd and 33rd 64-bit words.
PRELUDE = r"""
$cedarRusage = Quiet @ ForeignFunctionLoad["/usr/lib/system/libsystem_kernel.dylib",
  "proc_pid_rusage", {"CInt", "CInt", "RawPointer"::["UnsignedInteger64"]} -> "CInt"];
$cedarBuffer = Quiet @ RawMemoryAllocate["UnsignedInteger64", 64];
cedarCounters[] := If[Head[$cedarRusage] === ForeignFunction,
  $cedarRusage[$ProcessID, 4, $cedarBuffer];
  {RawMemoryRead[$cedarBuffer, 31], RawMemoryRead[$cedarBuffer, 32]}, {0, 0}];
cedarEmit[assoc_] := (WriteString["stdout", "@@" <> ExportString[assoc, "RawJSON", "Compact" -> True] <> "\n"]);
SetAttributes[cedarOnce, HoldFirst];
cedarOnce[body_, limit_] := Module[{a, b, t, r},
  ClearSystemCache[];
  a = cedarCounters[];
  {t, r} = AbsoluteTiming[TimeConstrained[body, limit, $Aborted]];
  b = cedarCounters[];
  {b - a, t, r}];
$cedarFloor = Module[{rows = Table[cedarOnce[Null, 10], {9}]},
  Median /@ Transpose[rows[[All, 1]]]];
SetAttributes[cedarMeasure, HoldFirst];
(* Runs body warm times unmeasured, then up to reps measured times; stops
   early after a run longer than stop seconds. Returns {samples, result}. *)
cedarMeasure[body_, reps_, warm_, limit_, stop_] := Module[{rows = {}, one, r = Null},
  Do[cedarOnce[body, limit], {warm}];
  Do[
    one = cedarOnce[body, limit];
    r = one[[3]];
    AppendTo[rows, <|"instructions" -> Max[0, one[[1, 1]] - $cedarFloor[[1]]],
      "cycles" -> Max[0, one[[1, 2]] - $cedarFloor[[2]]], "seconds" -> one[[2]],
      "aborted" -> (r === $Aborted)|>];
    If[r === $Aborted || one[[2]] > stop, Break[]],
    {reps}];
  {rows, r}];
cedarNumericZero[e_] := Module[{v = Quiet[N[e, 40]]},
  If[NumericQ[v], Abs[v] < 10^-25, If[ListQ[v] && VectorQ[Flatten[v], NumericQ],
    Max[Abs[Flatten[v]]] < 10^-25, False]]];
"""


def kernel_path() -> str:
    """The kernel to run: `WOLFRAM_KERNEL`, a default install, or PATH."""
    configured = os.environ.get("WOLFRAM_KERNEL")
    if configured:
        return configured
    for candidate in DEFAULT_KERNELS:
        if Path(candidate).exists():
            return candidate
    for name in ("WolframKernel", "wolfram", "math"):
        found = shutil.which(name)
        if found:
            return found
    sys.exit("no Wolfram kernel found; set WOLFRAM_KERNEL")


def low_priority(command: list[str]) -> list[str]:
    """Background priority: `nice -n 19`, and on macOS `taskpolicy -b`
    (skipped for short trial runs with `CEDAR_MATHEMATICA_NICE_ONLY=1`)."""
    if platform.system() == "Darwin" and not os.environ.get("CEDAR_MATHEMATICA_NICE_ONLY"):
        return ["taskpolicy", "-b", "nice", "-n", "19", *command]
    if os.name == "posix":
        return ["nice", "-n", "19", *command]
    return command


def busy_reason(threshold: float) -> str | None:
    """Why the machine is too busy to add CPU load now, if it is."""
    if hasattr(os, "getloadavg"):
        load = os.getloadavg()[0]
        if load > threshold:
            return f"load {load:.1f} > {threshold:g}"
    try:
        listing = subprocess.run(
            ["ps", "-axo", "pid=,command="], capture_output=True, text=True, check=False
        ).stdout
    except OSError:
        return None
    me = os.getpid()
    for line in listing.splitlines():
        pid, _, command = line.strip().partition(" ")
        if "just/gate.py" in command and pid.isdigit() and int(pid) != me:
            return "a gate is running"
    return None


def wait_until_quiet(threshold: float, poll: float = 60.0, patience: float | None = None) -> None:
    """Waits while the machine is busy (see `busy_reason`)."""
    started = time.monotonic()
    while (reason := busy_reason(threshold)) is not None:
        if patience is not None and time.monotonic() - started > patience:
            print(f"  still busy ({reason}); going on", flush=True)
            return
        print(f"  waiting: {reason}", flush=True)
        time.sleep(poll)


def kernel_version() -> str:
    output = run_script('cedarEmit[<|"version" -> $Version, "processors" -> $ProcessorCount|>]', 900)
    return output[0].get("version", "unknown") if output else "unknown"


def run_script(body: str, timeout: float) -> list[dict]:
    """Runs PRELUDE + body in a fresh kernel; returns the emitted objects."""
    script = PRELUDE + "\n" + body + "\nExit[0];\n"
    path = Path(os.environ.get("TMPDIR", "/tmp")) / f"cedar-mathematica-{os.getpid()}.wl"
    path.write_text(script, encoding="utf-8")
    try:
        completed = subprocess.run(
            low_priority([kernel_path(), "-noprompt", "-script", str(path)]),
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        output = completed.stdout
    except subprocess.TimeoutExpired as expired:
        output = expired.stdout.decode() if isinstance(expired.stdout, bytes) else (expired.stdout or "")
        output += '\n@@{"error": "kernel timeout"}'
    finally:
        path.unlink(missing_ok=True)
    rows = []
    for line in output.splitlines():
        if line.startswith("@@"):
            rows.append(json.loads(line[2:]))
    if not rows:
        rows.append({"error": "no output", "stdout": output[-2000:]})
    return rows


class Session:
    """One kernel kept running across many measurements (one per sweep), so
    paired rounds can alternate Cedar processes and kernel calls without a
    kernel start each time. Each `run` sends one line of code and reads the
    emitted objects up to a sentinel; a hung call kills and restarts it."""

    def __init__(self):
        self.process = None
        self.lines = None

    def _start(self):
        import queue
        import threading

        self.process = subprocess.Popen(
            low_priority([kernel_path(), "-noprompt"]),
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
        )
        self.lines = queue.Queue()

        def pump(stream, lines):
            for text in stream:
                lines.put(text)
            lines.put(None)

        threading.Thread(target=pump, args=(self.process.stdout, self.lines), daemon=True).start()
        self.run(" ".join(line.strip() for line in PRELUDE.splitlines() if line.strip()), 900)

    def run(self, code: str, timeout: float) -> list[dict]:
        import queue

        if self.process is None or self.process.poll() is not None:
            self.close()
            self._start()
        line = " ".join(code.split("\n"))
        self.process.stdin.write(f"({line}); WriteString[\"stdout\", \"@@DONE\\n\"];\n")
        self.process.stdin.flush()
        rows, deadline = [], time.monotonic() + timeout
        while True:
            try:
                text = self.lines.get(timeout=max(0.0, deadline - time.monotonic()))
            except queue.Empty:
                self.close()
                rows.append({"error": "kernel timeout"})
                return rows
            if text is None:
                self.close()
                rows.append({"error": "kernel exited"})
                return rows
            if text.startswith("@@DONE"):
                return rows
            if text.startswith("@@"):
                rows.append(json.loads(text[2:]))

    def close(self):
        if self.process is not None:
            self.process.kill()
            self.process.wait()
            self.process = None
