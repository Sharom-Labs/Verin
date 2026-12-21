# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Fingerprints for the source and LLBC stages of a passing extraction.

Source hits skip both tools. LLBC hits skip only Aeneas and the comparison.
Unreadable inputs never hit. Pass history is bounded and shared by worktrees.
"""

import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERSION = b"extract-fingerprint-3"
DRIVER_FILES = ("just/extract_model.py", "just/extract_cache.py", "just/extract_leaves.py",
                "just/lean_environment.py")
KEPT = 50  # passing fingerprints kept per step

# Step name: (extracted package, script, committed output).
EXTRACTIONS = {
    "extract-arithmetic": (
        "verin-arithmetic", "just/extract_arithmetic.py", "lean/Verin/Extracted/Arithmetic/Model.lean"
    ),
    "extract-polynomials": (
        "verin-polynomials", "just/extract_polynomials.py", "lean/Verin/Extracted/Polynomials/Model.lean"
    ),
    "extract-elementary": (
        "verin-elementary-functions", "just/extract_elementary.py",
        "lean/Verin/Extracted/Elementary/Model.lean",
    ),
    "extract-lean-translation": (
        "verin-lean", "just/extract_lean_translation.py", "lean/Verin/Extracted/Translation/Model.lean"
    ),
    "extract-checking": (
        "verin-checking", "just/extract_checking.py", "lean/Verin/Extracted/Checking/Gaussian.lean"
    ),
}
# Model imports made by the linkers (including transitive imports).
MODEL_DEPS = {
    "extract-elementary": ("extract-arithmetic",),
    "extract-polynomials": ("extract-arithmetic",),
    "extract-checking": ("extract-arithmetic", "extract-polynomials"),
}


def core_manifest(step: str) -> Path:
    return Path("lean/Verin/Extracted") / f"{step.removeprefix('extract-')}-core.txt"


def leaf_paths(step: str) -> list[Path]:
    directory = Path(EXTRACTIONS[step][2]).parent / "Leaves"
    return sorted(path.relative_to(ROOT) for path in (ROOT / directory).rglob("*.lean"))


def upstream_leaves(step: str) -> list[Path]:
    return [path for dep in MODEL_DEPS.get(step, ()) for path in leaf_paths(dep)]


def extraction_files(step: str):
    _, script, output = EXTRACTIONS[step]
    return (*DRIVER_FILES, script, output, core_manifest(step), *leaf_paths(step), *upstream_leaves(step))


CONFIGURATION = ("Cargo.toml", "Cargo.lock", "rust-toolchain", "rust-toolchain.toml")
CARGO_CONFIG = ("config", "config.toml")
COMPILER_VARIABLES = (
    "PATH", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "CC", "CXX", "AR", "CFLAGS", "CPPFLAGS",
    "CXXFLAGS", "HOME", "OCAMLRUNPARAM", "CAMLRUNPARAM", "DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH",
)
COMPILER_PREFIXES = ("CARGO_", "RUST", "CHARON_", "CC_", "CXX_", "AR_", "CFLAGS_")


def _add_config(digest, name: bytes, file: Path) -> None:
    try:
        content = b"present\0" + file.read_bytes()
    except FileNotFoundError:
        # A broken symlink is not the same input as a nonexistent file.
        if file.is_symlink():
            raise
        content = b"absent"
    _add(digest, name, content)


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
                _add_config(digest, name.encode(), ROOT / name)
            home = Path(self.environment.get("CARGO_HOME", Path.home() / ".cargo"))
            if not home.is_absolute():
                return None  # relative to the extracted package, not this process
            for i, directory in enumerate((home, *(p / ".cargo" for p in (ROOT, *ROOT.parents)))):
                for name in CARGO_CONFIG:
                    _add_config(digest, f"cargo-config:{i}:{name}".encode(), directory / name)
            for name, value in sorted(self.environment.items()):
                if name in COMPILER_VARIABLES or name.startswith(COMPILER_PREFIXES):
                    _add(digest, name.encode(), value.encode())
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
        package, _, _ = EXTRACTIONS[step]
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
            for directory in (ROOT / "crates", ROOT / "crates" / package.removeprefix("verin-")):
                for name in CARGO_CONFIG:
                    config = directory / ".cargo" / name
                    _add_config(digest, str(config.relative_to(ROOT)).encode(), config)
            generated = [os.fsencode(path) for path in extraction_files(step)]
            for name in sorted(set(listed.split(b"\0")) - {b""}) + generated:
                file = ROOT / os.fsdecode(name)
                _add(digest, name, file.read_bytes())
            return digest.hexdigest()
        except (OSError, ValueError, subprocess.CalledProcessError):
            return None


def normalize_llbc(llbc: Path) -> bool:
    """Strip only embedded source-file contents, not names, spans or AST fields.

    Known Charon JSON schema. Aeneas reads these contents only for diagnostics;
    keep spans in the translation input for diagnostics, even though the
    model writer removes their coordinates from the emitted Lean comments.
    Hash exactly the input that Aeneas reads. On an unknown format, leave
    the original alone and run without a stage-two key.
    """
    try:
        data = json.loads(llbc.read_bytes())
        if (not isinstance(data, dict) or data.get("charon_version") != "0.1.343"
                or data.get("has_errors") is not False):
            return False
        files = data["translated"]["files"]
        if not isinstance(files, list):
            return False
        for file in files:
            if file is None:  # unoccupied file id
                continue
            if (not isinstance(file, dict) or set(file) != {"id", "name", "crate_name", "contents"}
                    or not isinstance(file["contents"], (str, type(None)))):
                return False
            file["contents"] = None
        encoded = json.dumps(data, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    except (KeyError, TypeError, ValueError, OSError):
        return False
    temporary = llbc.with_suffix(".normalized")
    try:
        temporary.write_bytes(encoded)
        os.replace(temporary, llbc)
    except OSError:
        return False
    return True


def llbc_fingerprint(step: str, llbc: Path) -> str | None:
    """Fingerprint the translation and the exact output it must match."""
    try:
        aeneas, charon = (shutil.which(name) for name in ("aeneas", "charon"))
        if aeneas is None or charon is None:
            return None
        charon = Path(charon).resolve()
        driver = charon.with_name("charon-driver" + charon.suffix)
        digest = hashlib.sha256(VERSION + b"/llbc")
        _add(digest, b"step", step.encode())
        _add(digest, b"llbc", llbc.read_bytes())
        for tool in (Path(aeneas).resolve(), charon, driver):
            _add(digest, tool.name.encode(), tool.read_bytes())
        for name in ("OCAMLRUNPARAM", "CAMLRUNPARAM", "DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
            _add(digest, name.encode(), os.environ.get(name, "").encode())
        for path in extraction_files(step):
            _add(digest, os.fsencode(path), (ROOT / path).read_bytes())
        return digest.hexdigest()
    except OSError:
        return None


def _add(digest, name: bytes, content: bytes) -> None:
    digest.update(len(name).to_bytes(8, "little") + name)
    digest.update(len(content).to_bytes(8, "little") + content)


def _store(common: Path) -> Path:
    return common / "cedar-gate-history" / "extract-passed.json"


def _read_passes(common: Path) -> dict:
    try:
        stored = json.loads(_store(common).read_text(encoding="utf-8"))
        return stored if isinstance(stored, dict) else {}
    except (OSError, ValueError):
        return {}


def passed_before(common: Path, step: str, fingerprint: str | None) -> bool:
    if fingerprint is None:
        return False
    entries = _read_passes(common).get(step)
    return isinstance(entries, list) and fingerprint in entries


def record_pass(common: Path, step: str, fingerprint: str) -> None:
    """Best-effort publication, serialized across both cache stages."""
    from machine_lock import machine_lock

    path = _store(common)
    temporary = path.with_suffix(f".json.{os.getpid()}")
    try:
        with machine_lock("extract-cache"):
            path.parent.mkdir(parents=True, exist_ok=True)
            stored = _read_passes(common)
            entries = stored.get(step)
            entries = entries if isinstance(entries, list) else []
            kept = [f for f in entries if f != fingerprint] + [fingerprint]
            stored[step] = kept[-KEPT:]
            temporary.write_text(json.dumps(stored, indent=1), encoding="utf-8")
            os.replace(temporary, path)
    except OSError:
        pass  # An unavailable cache must never affect an extraction result.
