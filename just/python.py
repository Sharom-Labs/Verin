# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Python binding tasks in this worktree's .venv.

    python.py test [pytest options]   build (debug) and run tests/python
    python.py surfaces                build and run cross-language contract tests
    python.py measure                 build (release) and count instructions
                                      per call on each Python call path
"""

import os
import subprocess
import sys
from pathlib import Path

from source_stamp import source_stamp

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


def pinned_python() -> str:
    """The Python version in .python-version (a uv-managed interpreter)."""
    return (ROOT / ".python-version").read_text().strip()


def venv_matches(version: str) -> bool:
    configuration = VENV / "pyvenv.cfg"
    if not configuration.exists():
        return False
    for line in configuration.read_text().splitlines():
        key, _, value = line.partition("=")
        if key.strip() in ("version_info", "version"):
            return value.strip().startswith(version + ".")
    return False


def build(*options: str) -> None:
    version = pinned_python()
    if not venv_matches(version):
        run("uv", "venv", "--clear", "--managed-python", "--python", version, VENV)
    run("uv", "pip", "install", "--quiet", "--python", VENV, "maturin>=1.9,<2", "pytest")
    run(
        BIN / "maturin",
        "develop",
        "--uv",
        "--quiet",
        *options,
        "--manifest-path",
        ROOT / "crates" / "python" / "Cargo.toml",
        VIRTUAL_ENV=str(VENV),
        VERIN_SOURCE_STAMP=source_stamp(),
    )


def main() -> None:
    task, *arguments = sys.argv[1:] or ["test"]
    if task == "test":
        build()
        # Tests run with the disk cache off; cache tests turn it on in a
        # temporary folder.
        run(
            BIN / "python", "-m", "pytest", "-q", ROOT / "tests" / "python",
            "-m", "not slow", *arguments,
            VERIN_CACHE="off",
        )
    elif task == "surfaces":
        build()
        run(BIN / "python", "-m", "pytest", "-q", ROOT / "tests" / "cross_surface",
            *arguments, VERIN_CACHE="off")
    elif task == "measure":
        build("--release")
        # Every timing harness runs with the disk cache off.
        run(BIN / "python", ROOT / "just" / "measure_python_calls.py", *arguments, VERIN_CACHE="off")
    else:
        sys.exit(f"unknown task '{task}'; the tasks are 'test', 'surfaces' and 'measure'")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as failure:
        sys.exit(failure.returncode)
