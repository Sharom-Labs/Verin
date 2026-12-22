"""The Verin side of `just bench-mathematica`: the `sweep` example of
`verin-benchmarks` (release), and translating Verin's code-form results
into Wolfram Language text for checking answers in the kernel.
"""

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from mathematica_kernel import bench_environment, low_priority

ROOT = Path(__file__).resolve().parent.parent
EXECUTABLE = ROOT / "target" / "release" / "examples" / ("sweep.exe" if os.name == "nt" else "sweep")

# Verin function name -> Wolfram head. Containers become lists.
NAMES = {
    "log": "Log", "exp": "Exp", "sin": "Sin", "cos": "Cos", "tan": "Tan",
    "arcsin": "ArcSin", "arccos": "ArcCos", "arctan": "ArcTan", "sinh": "Sinh", "sec": "Sec", "csc": "Csc", "cot": "Cot",
    "cosh": "Cosh", "tanh": "Tanh", "sqrt": "Sqrt", "abs": "Abs", "sign": "Sign",
    "conjugate": "Conjugate", "real_part": "Re", "imaginary_part": "Im",
    "gamma": "Gamma", "factorial": "Factorial", "error_function": "Erf",
    "bessel_j": "BesselJ", "haversine": "Haversine", "versine": "verinVersine",
    "Rational": "Rational", "Matrix": "Identity", "matrix": "List", "Tuple": "List", "FiniteSet": "List",
    "root_of": "verinRootOf", "Piecewise": "verinPiecewise", "Integer": "Identity", "Vector": "List",
}
CONSTANTS = {"pi": "Pi", "E": "E", "I": "I", "oo": "Infinity", "infinity": "Infinity", "nan": "Indeterminate"}
TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_][A-Za-z_0-9]*)|(\*\*)|(\.)|(.))")


def build() -> None:
    """Let Cargo check freshness, including the selected revision and features."""
    subprocess.run(
        low_priority([
            "cargo", "build", "--release", "--locked", "--quiet", "-p", "verin-benchmarks",
            "--bin", "verin-benchmarks", "--example", "sweep",
        ]),
        cwd=ROOT, env=dict(bench_environment(), CARGO_BUILD_JOBS="2"), check=True,
    )


def _invoke(request: dict | list[dict], timeout: float, executable: Path) -> dict | list[dict]:
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as handle:
        json.dump(request, handle)
        path = handle.name
    try:
        completed = subprocess.run(
            low_priority([str(executable), path]),
            capture_output=True, text=True, timeout=timeout, check=False,
            env=dict(bench_environment(), VERIN_CACHE="off"),
        )
    except subprocess.TimeoutExpired:
        return {"error": f"timeout after {timeout:g} s"}
    finally:
        Path(path).unlink(missing_ok=True)
    if completed.returncode != 0:
        return {"error": f"exit {completed.returncode}: {completed.stderr[-1500:]}"}
    try:
        return json.loads(completed.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {"error": f"no sweep JSON: {completed.stdout[-300:]} {completed.stderr[-300:]}"}


def run(request: dict, timeout: float, executable: Path = EXECUTABLE) -> dict:
    """Run one request and return the sweep example's JSON or an error."""
    result = _invoke(request, timeout, executable)
    return result if isinstance(result, dict) else {"error": "expected one sweep result"}


def run_many(requests: list[dict], timeout: float, executable: Path = EXECUTABLE) -> list[dict] | None:
    """Return complete ordered results, or None so the caller can retry singly."""
    result = _invoke(requests, timeout, executable)
    if isinstance(result, list) and len(result) == len(requests) and all(isinstance(r, dict) for r in result):
        return result
    return None


def _skip_group(text: str, start: int) -> int:
    """The index after the parenthesized group opening at `start`."""
    depth = 0
    for index in range(start, len(text)):
        if text[index] == "(":
            depth += 1
        elif text[index] == ")":
            depth -= 1
            if depth == 0:
                return index + 1
    raise ValueError("unbalanced parentheses")


def _receiver_start(parts):
    """The last atom, parenthesized expression, or call in translated tokens."""
    if not parts:
        raise ValueError("a method needs a receiver")
    depth = 0
    for i in range(len(parts) - 1, -1, -1):
        token = parts[i]
        if token in (")", "]", "}"):
            depth += 1
        elif token.endswith(("(", "[", "{")):
            depth -= 1
            if depth == 0:
                return i
        elif depth == 0 and re.fullmatch(r"[A-Za-z0-9_$]+", token):
            return i
        elif depth == 0:
            break
    raise ValueError("unrecognized method receiver")


def to_wolfram(text: str) -> str:
    """Verin code form -> Wolfram Language input form. Conditions attached
    with `.assume(...)` are dropped. Unrecognized methods raise ValueError."""
    text = text.strip()
    text = re.sub(r'Function\("([A-Za-z][A-Za-z0-9]*)", codomain=Complexes\)', r"\1", text)
    text = re.sub(r'Symbol\("([A-Za-z][A-Za-z0-9]*)"\)', r"\1", text)
    output = []
    closers = []
    position = 0
    while position < len(text):
        match = TOKEN.match(text, position)
        if match is None:
            break
        number, name, power, dot, other = match.groups()
        position = match.end()
        if number is not None:
            output.append(number)
        elif name is not None:
            if position < len(text) and text[position] == "(":
                output.append(NAMES.get(name, name) + "[")
                closers.append(("]", len(output) - 1))
                position += 1
            else:
                output.append(CONSTANTS.get(name, name.replace("_", "U")))
        elif power is not None:
            output.append("^")
        elif dot is not None:
            if text.startswith("sign()", position):
                output.insert(_receiver_start(output), "Sign[")
                output.append("]")
                position += len("sign()")
                continue
            method = re.match(r"([A-Za-z_]+)\(", text[position:])
            if method and method.group(1) == "assume":
                position = _skip_group(text, position + len(method.group(1)))
            else:
                raise ValueError(f"method call at {position}: {text[position:position + 30]!r}")
        elif other in ("[", "]"):
            output.append("{" if other == "[" else "}")
        elif other == "(":
            output.append("(")
            closers.append((")", len(output) - 1))
        elif other == "," and closers:
            close, start = closers[-1]
            if close == ")":
                output[start] = "{"
                closers[-1] = ("}", start)
            output.append(",")
        elif other == ")":
            if not closers:
                raise ValueError("unbalanced parentheses")
            close, start = closers.pop()
            if output[-1] == ",":
                output.pop()
            if close == ")" and start == len(output) - 1:
                output[start], close = "{", "}"
            output.append(close)
        elif other == "&":
            output.append("&&")
        elif other == "|":
            output.append("||")
        elif other == "~":
            output.append("!")
        else:
            output.append(other)
    if closers:
        raise ValueError("unbalanced parentheses")
    return "".join(output)
