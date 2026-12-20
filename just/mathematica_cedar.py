"""The Cedar side of `just bench-mathematica`: the `sweep` example of
`cedar-benchmarks` (release), and translating Cedar's code-form results
into Wolfram Language text for checking answers in the kernel.
"""

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from mathematica_kernel import low_priority

ROOT = Path(__file__).resolve().parent.parent
EXECUTABLE = ROOT / "target" / "release" / "examples" / ("sweep.exe" if os.name == "nt" else "sweep")

# Cedar function name -> Wolfram head. Containers become lists.
NAMES = {
    "log": "Log", "exp": "Exp", "sin": "Sin", "cos": "Cos", "tan": "Tan",
    "arcsin": "ArcSin", "arccos": "ArcCos", "arctan": "ArcTan", "sinh": "Sinh",
    "cosh": "Cosh", "tanh": "Tanh", "sqrt": "Sqrt", "abs": "Abs", "sign": "Sign",
    "Rational": "Rational", "matrix": "List", "Tuple": "List", "FiniteSet": "List",
    "root_of": "cedarRootOf", "Piecewise": "cedarPiecewise", "Integer": "Identity",
}
CONSTANTS = {"pi": "Pi", "E": "E", "I": "I", "oo": "Infinity", "infinity": "Infinity", "nan": "Indeterminate"}
TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_][A-Za-z_0-9]*)|(\*\*)|(\.)|(.))")


def build() -> None:
    """Builds the sweep example at background priority, unless it is newer
    than every source file of the engine and harness."""
    if EXECUTABLE.exists():
        built = EXECUTABLE.stat().st_mtime
        sources = list((ROOT / "crates").glob("*/src/**/*.rs")) + list((ROOT / "crates").glob("benchmarks/examples/*.rs"))
        if all(path.stat().st_mtime < built for path in sources):
            return
    environment = dict(os.environ, CARGO_BUILD_JOBS="1")
    subprocess.run(
        low_priority(["cargo", "build", "--release", "--quiet", "-p", "cedar-benchmarks", "--example", "sweep"]),
        cwd=ROOT, env=environment, check=True,
    )


def run(request: dict, timeout: float) -> dict:
    """Runs one request; returns the sweep example's JSON (or an error)."""
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as handle:
        json.dump(request, handle)
        path = handle.name
    try:
        completed = subprocess.run(
            low_priority([str(EXECUTABLE), path]),
            capture_output=True, text=True, timeout=timeout, check=False,
            env=dict(os.environ, CEDAR_CACHE="off"),
        )
    except subprocess.TimeoutExpired:
        return {"error": f"timeout after {timeout:g} s"}
    finally:
        Path(path).unlink(missing_ok=True)
    if completed.returncode != 0:
        return {"error": f"exit {completed.returncode}: {completed.stderr[-1500:]}"}
    return json.loads(completed.stdout.strip().splitlines()[-1])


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


def to_wolfram(text: str) -> str:
    """Cedar code form -> Wolfram Language input form. Conditions attached
    with `.assume(...)` are dropped; other method calls are not handled."""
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
                closers.append("]")
                position += 1
            else:
                output.append(CONSTANTS.get(name, name.replace("_", "U")))
        elif power is not None:
            output.append("^")
        elif dot is not None:
            method = re.match(r"([A-Za-z_]+)\(", text[position:])
            if method and method.group(1) == "assume":
                position = _skip_group(text, position + len(method.group(1)))
            else:
                raise ValueError(f"method call at {position}: {text[position:position + 30]!r}")
        elif other == "(":
            output.append("(")
            closers.append(")")
        elif other == ")":
            output.append(closers.pop())
        elif other == "&":
            output.append("&&")
        elif other == "|":
            output.append("||")
        elif other == "~":
            output.append("!")
        else:
            output.append(other)
    return "".join(output)
