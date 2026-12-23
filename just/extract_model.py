"""Run worktree-local Charon, then serialize Aeneas and model checking."""

import argparse
import os
import re
import subprocess
import time
from pathlib import Path
from tempfile import TemporaryDirectory

from extract_cache import (
    EXTRACTIONS, ROOT, core_manifest, leaf_paths, llbc_fingerprint, normalize_llbc,
    passed_before, record_pass, upstream_leaves,
)
from extract_leaves import partition, publish
from lean_environment import artifact_cache
from machine_lock import machine_lock
from toolchain import problem as toolchain_problem


def normalize_source_locations(text: str) -> str:
    """Keep source paths but drop declaration and macro span coordinates."""
    return re.sub(
        r"^[ \t]+Source: '[^\n]*$",
        lambda match: re.sub(r", lines \d+:\d+-\d+:\d+", "", match[0]),
        text,
        flags=re.M,
    )


def extract(step, flags, transform, description, *, cargo_flags=()):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--gate-cache", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.gate_cache is not None and not args.check:
        parser.error("--gate-cache requires --check")
    if (wrong := toolchain_problem()) is not None:
        parser.exit(1, f"toolchain: {wrong}\n")
    package, _, output = EXTRACTIONS[step]
    output = Path(output)
    cwd = ROOT / "crates" / package.removeprefix("verin-")
    (ROOT / "target").mkdir(exist_ok=True)
    environment = artifact_cache(dict(os.environ))
    # Charon and its LLBC use this worktree's build output and temporary files.
    with TemporaryDirectory(dir=ROOT / "target") as directory:
        work = Path(directory)
        llbc = work / "model.llbc"
        charon = time.perf_counter()
        command = ["charon", "cargo", "--preset=aeneas", *flags, "--dest-file", llbc]
        if cargo_flags:
            command.extend(("--", *cargo_flags))
        subprocess.run(command, cwd=cwd, env=environment, check=True)
        charon_seconds = time.perf_counter() - charon
        key = None
        entry = f"{step}:llbc"
        if args.gate_cache is not None and normalize_llbc(llbc):
            key = llbc_fingerprint(step, llbc)
            if passed_before(args.gate_cache, entry, key):
                print(f"Charon {charon_seconds:.3f}s; Aeneas skipped: LLBC unchanged since a passing check")
                return
        with machine_lock("extract"):
            aeneas = time.perf_counter()
            subprocess.run(["aeneas", "-backend", "lean", llbc, "-dest", work],
                           env=environment, check=True)
            compare = time.perf_counter()
            model = normalize_source_locations(
                transform((work / "Model.lean").read_text(encoding="utf-8"))
            )
            expected = partition(ROOT, output, core_manifest(step), upstream_leaves(step), model)
            stale = publish(ROOT, expected, leaf_paths(step), check=args.check)
            if stale:
                paths = "\n  ".join(str(path) for path in stale)
                raise SystemExit(f"Stale generated Lean; run just {step}:\n  {paths}")
            compare_seconds = time.perf_counter() - compare
            if key is not None and key == llbc_fingerprint(step, llbc):
                record_pass(args.gate_cache, entry, key)
            print(f"Charon {charon_seconds:.3f}s; Aeneas {compare - aeneas:.3f}s; "
                  f"link and compare {compare_seconds:.3f}s")
