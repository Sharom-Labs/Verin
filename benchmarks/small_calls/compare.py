"""Interleave two release builds of the small-call probes on macOS."""

import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys


HERE = Path(__file__).resolve().parent
COMMON = (
    "loop", "workspace", "integer", "symbol", "construct", "add", "mul", "expand",
    "expand_observed", "subs", "numeric", "print", "expand_varying",
    "expand_varying_construct", "expand_varying_publish",
)
PYTHON_ONLY = ("generic_print", "lookup", "no_entry")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path, help="directory with verin/ and libverin_c.dylib")
    parser.add_argument("after", type=Path, help="directory with verin/ and libverin_c.dylib")
    parser.add_argument("--c-probe", type=Path, required=True)
    parser.add_argument("--surface", choices=("c", "python", "both"), default="both")
    args = parser.parse_args()
    surfaces = ("c", "python") if args.surface == "both" else (args.surface,)
    builds = [("before", args.before.resolve()), ("after", args.after.resolve())]
    for label, path in builds:
        if "c" in surfaces and not (path / "libverin_c.dylib").is_file():
            parser.error(f"{label} has no C shared library: {path}")
        if "python" in surfaces and not any((path / "verin").glob("_verin*.so")):
            parser.error(f"{label} has no Python extension: {path}")
    for surface in surfaces:
        ops = COMMON + (PYTHON_ONLY if surface == "python" else ("context",))
        for index, op in enumerate(ops):
            command = (
                [sys.executable, HERE / "calls.py", op]
                if surface == "python" else [args.c_probe.resolve(), op]
            )
            samples = {label: [] for label, _ in builds}
            # Varying inputs need a fresh workspace every round. The warm
            # probes take their own medians with one workspace per process.
            for round_index in range(5 if op.startswith("expand_varying") else 3):
                for label, path in builds[::(-1 if (index + round_index) % 2 else 1)]:
                    env = dict(os.environ, PYTHONPATH=str(path), DYLD_LIBRARY_PATH=str(path), VERIN_CACHE="off")
                    values = subprocess.check_output(command, env=env, text=True).splitlines()
                    samples[label].append(statistics.median(map(float, values)))
            print(json.dumps(dict(surface=surface, operation=op, **{
                label: statistics.median(values) for label, values in samples.items()
            })), flush=True)


if __name__ == "__main__":
    main()
