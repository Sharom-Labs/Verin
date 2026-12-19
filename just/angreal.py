"""Exercise the local oracle through Angreal's uncached Lean integration tests."""

import os
import subprocess
import sys
from pathlib import Path

from machine_lock import machine_lock

ROOT = Path(__file__).resolve().parent.parent
REVISION = "bdcc2205f36cddec1b4bd14818729c8eb67226e8"


def test_verin(binary_dir: Path) -> int:
    # Do not silently fall back to an installed oracle when the build layout
    # is wrong. Resolve before changing directories (CARGO_TARGET_DIR may be relative).
    binary_dir = binary_dir.resolve()
    oracle = binary_dir / ("verin-oracle.exe" if os.name == "nt" else "verin-oracle")
    if not oracle.is_file() or not os.access(oracle, os.X_OK):
        raise SystemExit(f"missing local oracle {oracle}; check the Cargo target directory")
    checkout = Path(os.environ.get("ANGREAL_DIR", ROOT.parent.parent / "angreal" / "main")).resolve()
    env = {**os.environ, "PATH": str(binary_dir) + os.pathsep + os.environ["PATH"]}
    # Multiple Verin lanes may use the same Lake build. Never switch or
    # update the external checkout on behalf of a gate.
    with machine_lock("angreal"):
        if not (checkout / "Tests" / "Verin.lean").is_file():
            raise SystemExit(f"set ANGREAL_DIR to a prepared Angreal checkout at {REVISION}; checked {checkout}")
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=checkout, text=True, capture_output=True)
        changes = subprocess.run(
            ["git", "status", "--porcelain"], cwd=checkout, text=True, capture_output=True
        )
        if head.returncode or head.stdout.strip() != REVISION or changes.returncode or changes.stdout:
            raise SystemExit(f"set ANGREAL_DIR to a clean Angreal checkout at {REVISION}; checked {checkout}")
        return subprocess.run(["just", "test-verin"], cwd=checkout, env=env).returncode


if __name__ == "__main__":
    sys.exit(test_verin(Path(sys.argv[1])))
