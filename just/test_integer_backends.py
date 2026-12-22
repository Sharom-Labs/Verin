# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Run the same wide arithmetic contract with portable Rust and native GMP."""

import os
import struct
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> None:
    # Separately build just the leaf arithmetic test crate, never the workspace
    # or Python bindings. The ordinary gate and its timings stay portable.
    supported = sys.platform in {"darwin", "linux"} and struct.calcsize("P") == 8 and sys.byteorder == "little"
    for backend in ("rust", "gmp") if supported else ("rust",):
        features = ["--features", "gmp"] if backend == "gmp" else []
        print(f"Wide arithmetic contracts: {backend}", flush=True)
        subprocess.run(
            ["cargo", "test", "--locked", "-q", "-p", "verin-arithmetic", "--test", "arithmetic",
             *features, "--", "integer::backend::", "--ignored"],
            cwd=ROOT, env={**os.environ, "VERIN_TEST_INTEGER_BACKEND": backend}, check=True,
        )
    if not supported:
        print("GMP is not available on this platform; tested portable arithmetic only.")


if __name__ == "__main__":
    main()
