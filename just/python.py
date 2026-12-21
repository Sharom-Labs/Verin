# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Python binding tasks in this worktree's .venv.

    python.py test [pytest options]   build (debug) and run tests/python
    python.py test-gate              build with the gate's Rust artifacts and test
    python.py surfaces                build and run cross-language contract tests
    python.py measure                 build (release) and count instructions
                                      per call on each Python call path
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from source_stamp import source_stamp

ROOT = Path(__file__).resolve().parent.parent
VENV = ROOT / ".venv"
BIN = VENV / ("Scripts" if sys.platform == "win32" else "bin")
PYTHON = ROOT / "crates" / "python"
MANIFEST = PYTHON / "Cargo.toml"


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


def prepare(*packages: str) -> None:
    version = pinned_python()
    if not venv_matches(version):
        run("uv", "venv", "--clear", "--managed-python", "--python", version, VENV)
    run("uv", "pip", "install", "--quiet", "--python", VENV, *packages)


def build(*options: str) -> None:
    prepare("maturin>=1.9,<2", "pytest")
    run(
        BIN / "maturin",
        "develop",
        "--uv",
        "--quiet",
        *options,
        "--manifest-path",
        MANIFEST,
        VIRTUAL_ENV=str(VENV),
        VERIN_SOURCE_STAMP=source_stamp(),
    )


def gate_extension() -> Path:
    """Build the extension without applying its linker arguments to dependencies."""
    link = []
    if sys.platform == "darwin":
        # `cargo rustc` sends these to the cdylib alone; RUSTFLAGS would
        # force Cargo to rebuild the engine with a second artifact hash.
        link = ["--", "-C", "link-arg=-undefined", "-C", "link-arg=dynamic_lookup"]
    build = subprocess.run(
        ["cargo", "rustc", "--manifest-path", MANIFEST, "--lib", "--locked",
         "--features", "pyo3/extension-module", "--message-format=json-render-diagnostics", *link],
        cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True,
        env={**os.environ, "PYO3_PYTHON": str(BIN / "python")},
    )
    libraries: list[Path] = []
    for line in build.stdout.splitlines():
        message = json.loads(line)
        if (message.get("reason") == "compiler-artifact"
                and message["target"]["name"] == "_verin"
                and "cdylib" in message["target"]["crate_types"]):
            libraries.extend(Path(name) for name in message["filenames"]
                             if Path(name).suffix in (".dylib", ".so", ".dll"))
    if len(libraries) != 1:
        sys.exit(f"expected one Verin extension from Cargo, got {libraries}")
    return libraries[0]


def test(arguments: list[str], **environment: str) -> None:
    # Tests run with the disk cache off; cache tests turn it on in a temporary folder.
    run(BIN / "python", "-m", "pytest", "-q", ROOT / "tests" / "python",
        "-m", "not slow", *arguments, VERIN_CACHE="off", **environment)


def gate_test(arguments: list[str]) -> None:
    if not os.environ.get("VERIN_SOURCE_STAMP"):
        sys.exit("test-gate must use the same VERIN_SOURCE_STAMP as the Rust gate steps")
    prepare("pytest")
    extension = gate_extension()
    # Test the exact artifact just compiled without touching the editable install.
    with tempfile.TemporaryDirectory(prefix="verin-gate-python-") as directory:
        package = Path(directory) / "verin"
        shutil.copytree(PYTHON / "python" / "verin", package,
                        ignore=shutil.ignore_patterns("__pycache__", "_verin*.so", "_verin*.pyd"))
        name = "_verin.pyd" if sys.platform == "win32" else "_verin.abi3.so"
        shutil.copy2(extension, package / name)
        test(arguments, PYTHONPATH=directory)


def main() -> None:
    task, *arguments = sys.argv[1:] or ["test"]
    if task == "test":
        build()
        test(arguments)
    elif task == "test-gate":
        gate_test(arguments)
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
