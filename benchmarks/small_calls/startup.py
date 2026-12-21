"""Interleave fresh macOS processes for Python import and workspace setup.

Pass two absolute release-package directories, each containing verin/.
Instructions are sampled before and after each phase; peak RSS is separate.
"""

import argparse
import ctypes
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import sys


def child():
    libc = ctypes.CDLL(None)
    buffer = ctypes.create_string_buffer(512)
    pid = os.getpid()

    def instructions():
        if libc.proc_pid_rusage(pid, 4, buffer):  # RUSAGE_INFO_V4
            raise OSError("proc_pid_rusage failed")
        return int.from_bytes(buffer.raw[248:256], "little")

    start = instructions()
    import verin
    imported = instructions()
    workspace = verin.Workspace()
    created = instructions()
    with workspace:
        x = verin.Symbol("first")
    scoped = instructions()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    assert (x + 1).expand().evaluate() == x + 1
    print(json.dumps(dict(import_insns=imported-start, first_workspace=created-imported,
                          first_scoped_symbol=scoped-created, peak_rss_bytes=rss)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--pairs", type=int, default=21)
    args = parser.parse_args()
    if sys.platform != "darwin" or os.uname().machine != "arm64":
        parser.error("requires macOS on Apple Silicon")
    if args.pairs < 1:
        parser.error("--pairs must be positive")
    packages = [path.resolve() for path in (args.before, args.after)]
    for path in packages:
        if not any((path / "verin").glob("_verin*.so")):
            parser.error(f"missing release extension: {path}")

    def run(path):
        return json.loads(subprocess.check_output(
            [sys.executable, __file__, "--child"],
            env={**os.environ, "PYTHONPATH": str(path), "PYTHONHASHSEED": "0",
                 "VERIN_CACHE": "off"},
        ))

    # Warm the filesystem and bytecode caches, not the fresh interpreters.
    for path in packages:
        run(path)
    samples = [[], []]
    for pair in range(args.pairs):
        for index in ((0, 1) if pair % 2 == 0 else (1, 0)):
            samples[index].append(run(packages[index]))
    print(json.dumps({
        side: {key: int(statistics.median(row[key] for row in rows)) for key in rows[0]}
        for side, rows in zip(("before", "after"), samples)
    }))


if __name__ == "__main__":
    child() if sys.argv[1:] == ["--child"] else main()
