"""Build ordinary and profile-ordered development wheels on macOS.

The profile only changes where the linker puts functions. Training and all
outputs are local; the installed Python package is not modified.
"""

import argparse
from collections import Counter, defaultdict
import os
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile

from source_stamp import source_stamp

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "crates" / "python" / "Cargo.toml"
VENV = ROOT / ".venv"
MOD = "_verin.abi3.so"
# Use small representative requests, not the timed comparison inputs.
SCALARS = (
    "pi", "log(3/2)", "exp(-7/8)", "sqrt(7/2)", "sqrt(9/8-I/4)",
    "sinh(-3/2)", "cosh(4/3)", "tanh(7/8)", "sin(1/4+I/8)",
    "arctan(3/4)", "log(9/4)*sin(3/5)+sqrt(7/3)*exp(-1/4)",
)
GENERAL = ("division", "format", "parse", "derivative", "expand", "simplify")


def train(index):
    from operator import truediv
    from verin import Expression, Float, Symbol

    if index < len(SCALARS):
        call = Expression.parse(SCALARS[index]).numeric
        args = ()
    else:
        name = GENERAL[index - len(SCALARS)]
        parse = Expression.parse
        match name:
            case "division":
                call, args = truediv, (Float("1.625", read_as="printed"), Float("0.987", read_as="printed"))
            case "format":
                call, args = str, (parse("(x+1/4)/(x^2+1)+exp(x/2)"),)
            case "parse":
                call, args = parse, ("(x+1/4)/(x^2+1)+exp(x/2)",)
            case "derivative":
                call, args = parse("cos(x^2)*exp(x/2)").derivative, (Symbol("x"),)
            case "expand":
                call, args = parse("(x+2*y)^4").expand, ()
            case "simplify":
                call, args = parse("sin(x)^2+cos(x)^2").simplify, ()
            case _:
                raise ValueError(name)
    call(*args)
    print("ready", flush=True)
    # The parent stops this one worker as soon as sampling is finished.
    while True:
        call(*args)


def build(maturin, python, directory, env, order=None):
    destination = directory / "package"
    wheels = directory / "wheel"
    command = [maturin, "build", "--offline", "--quiet", "--interpreter", python,
               "--manifest-path", MANIFEST, "--out", wheels]
    if order is not None:
        command += ["--", "-C", f"link-arg=-Wl,-order_file,{order}"]
    subprocess.run(command, cwd=ROOT, env=env, check=True)
    wheel, = wheels.glob("*.whl")
    with ZipFile(wheel) as package:
        package.extractall(destination)
    return destination


def samples(python, package, directory, env):
    # Give each workload one profile so the deepest expression doesn't get
    # all the samples solely because each invocation takes longer.
    env = {**env, "PYTHONPATH": str(package), "VERIN_CACHE": "off"}
    for index in range(len(SCALARS) + len(GENERAL)):
        report = directory / f"workload-{index:02d}.sample"
        with subprocess.Popen(
            [python, __file__, "--worker", str(index)], cwd=ROOT, env=env,
            stdout=subprocess.PIPE, text=True,
        ) as worker:
            try:
                if worker.stdout.readline() != "ready\n":
                    raise RuntimeError(f"Training workload {index} could not start")
                subprocess.run(["sample", str(worker.pid), "1", "1", "-file", report],
                               check=True, capture_output=True, timeout=20)
            finally:
                if worker.poll() is None:
                    worker.terminate()
        yield report


FRAME = re.compile(rf"\s(\d+) (\S+)\s+\(in {re.escape(MOD)}\)")


def text_symbols(package):
    listing = subprocess.check_output(["nm", "-nm", package / "verin" / MOD], text=True)
    return {line.split()[-1]: line.split()[0] for line in listing.splitlines()
            if " (__TEXT,__text) " in line}


def order_symbols(package, reports, order):
    # Only order text symbols from this exact binary. sample normally omits
    # Mach-O's leading underscore. Records after the call graph are totals,
    # not more stack frames.
    known = text_symbols(package)
    scores = defaultdict(float)
    for report in reports:
        hits = Counter()
        stacks = report.read_text(errors="replace").split("Total number in stack", 1)[0]
        for count, name in FRAME.findall(stacks):
            for candidate in ("_" + name, name):
                if candidate in known:
                    hits[candidate] += int(count)
                    break
        if not hits:
            raise RuntimeError(f"No matching Verin frames in {report}")
        total = max(hits.values())
        for symbol, count in hits.items():
            scores[symbol] += count / total
    order.write_text("".join(f"{symbol}\n" for symbol in sorted(scores, key=lambda k: (-scores[k], k))))
    return len(scores)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory under target/ for the builds and samples")
    args = parser.parse_args()
    if sys.platform != "darwin":
        parser.error("link ordering requires macOS sample and the Mach-O linker")
    python, maturin = (VENV / "bin" / name for name in ("python", "maturin"))
    if not python.is_file() or not maturin.is_file():
        parser.error("build the Python extension with just test-python first")
    out = args.output.resolve()
    if not out.is_relative_to(ROOT / "target"):
        parser.error("keep the wheel, order file and raw samples under target/")
    if out.exists():
        parser.error("choose a new output directory")
    out.mkdir(parents=True)
    env = {**os.environ, "VIRTUAL_ENV": str(VENV), "VERIN_PYTHON_SOURCE_STAMP": source_stamp()}
    control = build(maturin, python, out / "ordinary", env)
    order = out / "order.txt"
    count = order_symbols(control, samples(python, control, out, env), order)
    ordered = build(maturin, python, out / "ordered", env, order)
    # A linker that ignored the file would silently give a false comparison.
    before, after = text_symbols(control), text_symbols(ordered)
    moved = (before[s] != after[s] for s in order.read_text().splitlines() if s in before and s in after)
    if not any(moved):
        raise RuntimeError("The order file did not change any symbol addresses")
    print(f"{count} sampled symbols\nOrdinary: {control}\nOrdered:  {ordered}")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--worker"]:
        train(int(sys.argv[2]))
    else:
        main()
