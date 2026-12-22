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
import re
import tempfile
from pathlib import Path
from contextlib import contextmanager

from machine_lock import machine_lock

DEFAULT_KERNELS = [
    "/Applications/Wolfram Engine.app/Contents/MacOS/WolframKernel",
    "/Applications/Mathematica.app/Contents/MacOS/WolframKernel",
    "/Applications/Wolfram.app/Contents/MacOS/WolframKernel",
]

# Counters: proc_pid_rusage(pid, RUSAGE_INFO_V4) fills rusage_info_v4, whose
# ri_instructions and ri_cycles are the 32nd and 33rd 64-bit words.
PRELUDE = r"""
$verinRusage = Quiet @ ForeignFunctionLoad["/usr/lib/system/libsystem_kernel.dylib",
  "proc_pid_rusage", {"CInt", "CInt", "RawPointer"::["UnsignedInteger64"]} -> "CInt"];
$verinBuffer = Quiet @ RawMemoryAllocate["UnsignedInteger64", 64];
verinCounters[] := If[Head[$verinRusage] === ForeignFunction,
  $verinRusage[$ProcessID, 4, $verinBuffer];
  {RawMemoryRead[$verinBuffer, 31], RawMemoryRead[$verinBuffer, 32]}, {0, 0}];
verinEmit[assoc_] := (WriteString["stdout", "\n@@" <> ExportString[assoc, "RawJSON", "Compact" -> True] <> "\n"]);
SetAttributes[verinOnce, HoldFirst];
verinOnce[body_, limit_] := Module[{a, b, t, r},
  ClearSystemCache[];
  a = verinCounters[];
  {t, r} = AbsoluteTiming[TimeConstrained[body, limit, $Aborted]];
  b = verinCounters[];
  {b - a, t, r}];
$verinFloor = Module[{rows = Table[verinOnce[Null, 10], {9}]},
  Median /@ Transpose[rows[[All, 1]]]];
SetAttributes[verinMeasure, HoldFirst];
(* Runs body warm times unmeasured, then up to reps measured times; stops
   early after a run longer than stop seconds. Returns {samples, result}. *)
verinMeasure[body_, reps_, warm_, limit_, stop_] := Module[{rows = {}, one, r = Null},
  Do[If[verinOnce[body, limit][[3]] === $Aborted, Return[{{}, $Aborted}]], {warm}];
  Do[
    one = verinOnce[body, limit];
    r = one[[3]];
    AppendTo[rows, <|"instructions" -> Max[0, one[[1, 1]] - $verinFloor[[1]]],
      "cycles" -> Max[0, one[[1, 2]] - $verinFloor[[2]]], "seconds" -> one[[2]],
      "aborted" -> (r === $Aborted)|>];
    If[r === $Aborted || one[[2]] > stop, Break[]],
    {reps}];
  {rows, r}];
verinNumericZero[e_] := Module[{v = Quiet[N[e, 40]]},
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


BACKGROUND = (shutil.which("taskpolicy") or None) if platform.system() == "Darwin" else None
PRIORITY = ("background QoS; " if BACKGROUND else "") + "nice -n 10; load-governor exemption on the Wolfram kernel only"


def low_priority(command: list[str]) -> list[str]:
    if os.name != "posix":
        return command
    prefix = [BACKGROUND, "-b"] if BACKGROUND else []
    return [*prefix, "nice", "-n", "10", *command]


def kernel_command(*args: str) -> list[str]:
    return low_priority(["env", "GOVERNOR_EXEMPT=1", kernel_path(), *args])


def bench_environment() -> dict[str, str]:
    """Do not export the kernel's exemption to either Verin or Cargo."""
    return {key: value for key, value in os.environ.items() if key != "GOVERNOR_EXEMPT"}


def busy_reason(threshold: float | None, *, allow_gates: bool = False) -> str | None:
    """Apply the requested gate and load policy before wall timing."""
    if not allow_gates:
        listing = subprocess.check_output(["ps", "-axo", "args="], text=True)
        for line in listing.splitlines():
            if re.search(r"(?:^|[ /])gate\.py(?: |$)", line) and not line.startswith(("bash ", "/bin/bash ")):
                return "a gate is running"
    if threshold is not None and hasattr(os, "getloadavg"):
        load = os.getloadavg()[0]
        if load > threshold:
            return f"load {load:.1f} > {threshold:g}"
    return None


def wait_until_quiet(threshold: float | None = None, poll: float = 15.0, *, allow_gates: bool = False) -> None:
    """Waits while the machine is busy (see `busy_reason`)."""
    while (reason := busy_reason(threshold, allow_gates=allow_gates)) is not None:
        print(f"  waiting: {reason}", flush=True)
        time.sleep(poll)


@contextmanager
def measurement(threshold: float | None = None, *, allow_gates: bool = False):
    """Reserve the machine for one measurement, not for a run or load wait."""
    while True:
        wait_until_quiet(threshold, allow_gates=allow_gates)
        with machine_lock("mathematica", queued=True):
            # A gate or load spike may have arrived while we queued.
            if busy_reason(threshold, allow_gates=allow_gates) is None:
                yield
                return


def kernel_version() -> str:
    output = run_script('verinEmit[<|"version" -> $Version, "processors" -> $ProcessorCount|>]', 900)
    if len(output) != 1 or not output[0].get("version"):
        raise RuntimeError(f"Wolfram kernel did not report its version: {output}")
    return output[0]["version"]


def run_script(body: str, timeout: float, *, reserved: bool = False) -> list[dict]:
    """Runs PRELUDE + body in a fresh kernel; returns the emitted objects."""
    script = PRELUDE + "\n" + body + "\nExit[0];\n"
    if not reserved:
        wait_until_quiet()
    with tempfile.NamedTemporaryFile("w", suffix=".wl", delete=False, encoding="utf-8") as handle:
        handle.write(script)
        path = Path(handle.name)
    diagnostic = ""
    try:
        completed = subprocess.run(
            kernel_command("-noprompt", "-script", str(path)),
            env=bench_environment(),
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        output = completed.stdout
        diagnostic = f"exit {completed.returncode}: {completed.stderr[-1500:]}"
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
        rows.append({"error": "no output", "stdout": output[-2000:], "diagnostic": diagnostic})
    return rows


class ScriptSession:
    """Fresh script-mode kernel per call; useful without an interactive kernel."""

    def run(self, code, timeout, *, deadline=None):
        if deadline is None:
            return run_script(code, timeout)
        remaining = min(timeout, deadline - time.monotonic())
        if remaining <= 0:
            return [{'error': 'measurement budget exhausted'}]
        return run_script(code, remaining, reserved=True)

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()

    def close(self):
        pass


class Session:
    """One kernel kept running across many measurements (one per sweep), so
    paired rounds can alternate Verin processes and kernel calls without a
    kernel start each time. Each `run` sends one line of code and reads the
    emitted objects up to a sentinel; a hung call kills and restarts it."""

    def __init__(self):
        self.process = None
        self.lines = None

    def _start(self, timeout):
        import queue
        import threading

        self.process = subprocess.Popen(
            kernel_command("-noprompt"),
            env=bench_environment(),
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        self.lines = queue.Queue()

        def pump(stream, lines):
            try:
                with stream:
                    for text in stream:
                        lines.put(text)
            finally:
                lines.put(None)

        threading.Thread(target=pump, args=(self.process.stdout, self.lines), daemon=True).start()
        return self._exchange(" ".join(line.strip() for line in PRELUDE.splitlines() if line.strip()), timeout)

    def run(self, code: str, timeout: float, *, deadline: float | None = None) -> list[dict]:
        if deadline is None:
            wait_until_quiet()
        def remaining(limit):
            return limit if deadline is None else min(limit, deadline - time.monotonic())

        if self.process is None or self.process.poll() is not None:
            self.close()
            if remaining(900) <= 0:
                return [{"error": "measurement budget exhausted"}]
            errors = self._start(remaining(900))
            if errors:
                if deadline is None:
                    return errors
                # An absolute deadline covers startup and the call. Report
                # which failed so an interrupted startup is not a size cap.
                failure = errors[-1]
                return [{**failure, "error": f"kernel startup: {failure.get('error', 'unexpected output')}"}]
        timeout = remaining(timeout)
        if timeout <= 0:
            return [{"error": "measurement budget exhausted"}]
        # The interactive line reader is not intended for size-sweep results
        # or local fixture translations of hundreds of kilobytes.
        if len(code) >= 65536:
            with tempfile.NamedTemporaryFile("w", suffix=".wl", delete=False, encoding="utf-8") as handle:
                handle.write(code + "\n")
                path = Path(handle.name)
            try:
                return self._exchange(f"Get[{json.dumps(path.as_posix(), ensure_ascii=False)}];", timeout)
            finally:
                path.unlink(missing_ok=True)
        return self._exchange(" ".join(code.split("\n")), timeout)

    def _exchange(self, line: str, timeout: float) -> list[dict]:
        from collections import deque
        import queue

        try:
            self.process.stdin.write(f"({line}); WriteString[\"stdout\", \"\\n@@DONE\\n\"];\n")
            self.process.stdin.flush()
        except BrokenPipeError:
            # Drain the output pump: initialization may have printed why
            # it exited before accepting input.
            pass
        rows, deadline = [], time.monotonic() + timeout
        diagnostic = deque(maxlen=8)
        while True:
            try:
                text = self.lines.get(timeout=max(0.0, deadline - time.monotonic()))
            except queue.Empty:
                # A stopped process has not had a complete opportunity to
                # run the operation. Retain the charged time, not a size cap.
                suspended = False
                if os.name == "posix":
                    try:
                        state = subprocess.check_output(
                            ["ps", "-o", "stat=", "-p", str(self.process.pid)], text=True, timeout=1,
                        )
                        suspended = state.strip().startswith("T")
                    except (OSError, subprocess.SubprocessError):
                        pass
                self.close()
                rows.append({"error": "kernel suspended" if suspended else "kernel timeout",
                             "diagnostic": ''.join(diagnostic).strip()})
                return rows
            if text is None:
                try:
                    status = self.process.wait(timeout=min(0.1, max(0.0, deadline - time.monotonic())))
                except subprocess.TimeoutExpired:
                    status = None  # Stdout closed before the process exited.
                self.close()
                rows.append({"error": "kernel exited", "status": status,
                             "diagnostic": ''.join(diagnostic).strip()})
                return rows
            if text.startswith("@@DONE"):
                return rows
            if text.startswith("@@"):
                rows.append(json.loads(text[2:]))
            elif text.strip():
                diagnostic.append(text[-300:])

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()

    def close(self):
        if self.process is not None:
            self.process.kill()
            self.process.wait()
            try:
                self.process.stdin.close()
            except BrokenPipeError:
                pass
            self.process = None
