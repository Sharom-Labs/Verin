# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Lets the merge gate skip an extraction check (`just extract-* --check`)
whose inputs are byte for byte those of an earlier passing check.

An extraction's output is a function of its inputs, so a check that passed
on the same inputs passes again. The fingerprint of a check covers:

- every file (tracked, or new and not ignored) in the extracted crate and in
  each workspace crate it depends on, directly or not, through normal or
  build dependencies (Charon builds the library only, so dev-dependencies
  are not inputs);
- the workspace's Cargo.toml and Cargo.lock, and any rust-toolchain or
  .cargo/config file;
- the extraction script and the committed Model.lean it is compared with;
- the content of the charon, charon-driver, and aeneas binaries, and
  `rustc -vV` of the toolchain Charon uses;
- the environment variables that change how Rust code is compiled.

Anything that cannot be fingerprinted (a missing tool, a failing command)
means no fingerprint, and the check runs. Passing fingerprints are kept in
`<git-common-dir>/cedar-gate-history/extract-passed.json`, shared by every
worktree; each step keeps its most recent ones.
"""

import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERSION = b"extract-fingerprint-1"
KEPT = 50  # passing fingerprints kept per step

# Step name: (extracted package, script, committed output).
EXTRACTIONS = {
    "extract-arithmetic": (
        "cedar-arithmetic", "just/extract_arithmetic.py", "lean/Cedar/Extracted/Arithmetic/Model.lean"
    ),
    "extract-polynomials": (
        "cedar-polynomials", "just/extract_polynomials.py", "lean/Cedar/Extracted/Polynomials/Model.lean"
    ),
    "extract-elementary": (
        "cedar-elementary-functions", "just/extract_elementary.py",
        "lean/Cedar/Extracted/Elementary/Model.lean",
    ),
}
CONFIGURATION = (
    "Cargo.toml", "Cargo.lock", "rust-toolchain", "rust-toolchain.toml",
    ".cargo/config", ".cargo/config.toml",
)
COMPILER_VARIABLES = (
    "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS", "RUSTC",
    "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "RUSTUP_TOOLCHAIN", "CARGO_BUILD_TARGET",
)


def _run(command: list[str], environment: dict[str, str], cwd: Path = ROOT) -> str:
    return subprocess.run(
        command, cwd=cwd, env=environment, check=True, capture_output=True, text=True
    ).stdout


class Fingerprints:
    """Computes fingerprints for one gate run; `None` means run the check."""

    def __init__(self, environment: dict[str, str]):
        self.environment = environment
        self.shared = self._shared()
        self.graph = self._graph()

    def _shared(self) -> bytes | None:
        """The inputs every extraction shares: tools, toolchain, configuration."""
        try:
            digest = hashlib.sha256(VERSION)
            path = self.environment.get("PATH")
            charon = shutil.which("charon", path=path)
            aeneas = shutil.which("aeneas", path=path)
            if charon is None or aeneas is None:
                return None
            charon = Path(charon).resolve()
            driver = charon.parent / ("charon-driver" + charon.suffix)
            for binary in (charon, driver, Path(aeneas).resolve()):
                _add(digest, binary.name.encode(), binary.read_bytes())
            toolchain = _run([str(charon), "toolchain-path"], self.environment).strip()
            rustc = Path(toolchain) / "bin" / ("rustc.exe" if os.name == "nt" else "rustc")
            _add(digest, b"rustc", _run([str(rustc), "-vV"], self.environment).encode())
            for name in CONFIGURATION:
                file = ROOT / name
                _add(digest, name.encode(), file.read_bytes() if file.is_file() else b"<absent>")
            for name in COMPILER_VARIABLES:
                _add(digest, name.encode(), self.environment.get(name, "<unset>").encode())
            return digest.digest()
        except (OSError, subprocess.CalledProcessError):
            return None

    def _graph(self) -> dict | None:
        try:
            metadata = json.loads(
                _run(["cargo", "metadata", "--format-version", "1", "--offline"], self.environment)
            )
        except (OSError, subprocess.CalledProcessError, json.JSONDecodeError):
            return None
        packages = {package["id"]: package for package in metadata["packages"]}
        nodes = {node["id"]: node for node in metadata["resolve"]["nodes"]}
        return {"packages": packages, "nodes": nodes}

    def _crate_directories(self, name: str) -> list[Path] | None:
        """The extracted package's directory and those of the workspace
        packages it depends on (normal and build dependencies)."""
        if self.graph is None:
            return None
        packages, nodes = self.graph["packages"], self.graph["nodes"]
        start = [id for id, package in packages.items() if package["name"] == name]
        if len(start) != 1:
            return None
        seen, stack = set(), start
        while stack:
            id = stack.pop()
            if id in seen:
                continue
            seen.add(id)
            for dependency in nodes[id]["deps"]:
                kinds = {kind["kind"] for kind in dependency["dep_kinds"]}
                if kinds != {"dev"}:
                    stack.append(dependency["pkg"])
        directories = []
        for id in seen:
            package = packages[id]
            if package["source"] is not None:
                continue  # registry crates are pinned by Cargo.lock
            directories.append(Path(package["manifest_path"]).parent)
        return sorted(directories)

    def of(self, step: str) -> str | None:
        if self.shared is None or step not in EXTRACTIONS:
            return None
        package, script, output = EXTRACTIONS[step]
        directories = self._crate_directories(package)
        if directories is None:
            return None
        try:
            relative = [str(directory.relative_to(ROOT)) for directory in directories]
            listed = subprocess.run(
                ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", *relative],
                cwd=ROOT, check=True, capture_output=True,
            ).stdout
            digest = hashlib.sha256(self.shared)
            _add(digest, b"step", step.encode())
            for name in sorted(set(listed.split(b"\0")) - {b""}) + [script.encode(), output.encode()]:
                file = ROOT / name.decode()
                _add(digest, name, file.read_bytes() if file.is_file() else b"<absent>")
            return digest.hexdigest()
        except (OSError, ValueError, subprocess.CalledProcessError):
            return None


def _add(digest, name: bytes, content: bytes) -> None:
    digest.update(len(name).to_bytes(8, "little") + name)
    digest.update(len(content).to_bytes(8, "little") + content)


def _store(common: Path) -> Path:
    return common / "cedar-gate-history" / "extract-passed.json"


def passed_before(common: Path, step: str, fingerprint: str | None) -> bool:
    if fingerprint is None:
        return False
    try:
        return fingerprint in json.loads(_store(common).read_text(encoding="utf-8")).get(step, [])
    except (OSError, json.JSONDecodeError):
        return False


def record_pass(common: Path, step: str, fingerprint: str) -> None:
    """Adds a passing fingerprint; written atomically, last writer wins."""
    path = _store(common)
    path.parent.mkdir(parents=True, exist_ok=True)
    try:
        stored = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        stored = {}
    kept = [f for f in stored.get(step, []) if f != fingerprint] + [fingerprint]
    stored[step] = kept[-KEPT:]
    temporary = path.with_suffix(f".json.{os.getpid()}")
    temporary.write_text(json.dumps(stored, indent=1), encoding="utf-8")
    os.replace(temporary, path)
