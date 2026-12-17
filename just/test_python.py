# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Builds the Python extension into this worktree's .venv and runs the
Python suite (tests/python). Extra arguments go to pytest."""

import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VENV = ROOT / ".venv"
BIN = VENV / ("Scripts" if sys.platform == "win32" else "bin")


def run(*command: str | Path, **environment: str) -> None:
    subprocess.run(
        [str(part) for part in command],
        check=True,
        cwd=ROOT,
        env={**os.environ, **environment},
    )


def main() -> None:
    if not VENV.exists():
        run("uv", "venv", VENV)
    run("uv", "pip", "install", "--quiet", "--python", VENV, "maturin>=1.9,<2", "pytest")
    run(
        BIN / "maturin",
        "develop",
        "--uv",
        "--quiet",
        "--manifest-path",
        ROOT / "crates" / "python" / "Cargo.toml",
        VIRTUAL_ENV=str(VENV),
    )
    run(BIN / "python", "-m", "pytest", "-q", ROOT / "tests" / "python", *sys.argv[1:])


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as failure:
        sys.exit(failure.returncode)
