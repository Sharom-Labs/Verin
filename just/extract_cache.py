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
import stat
import subprocess
from pathlib import Path

from toolchain import problem as toolchain_problem

ROOT = Path(__file__).resolve().parent.parent
VERSION = b"extract-fingerprint-4"
DRIVER_FILES = ("just/extract_model.py", "just/extract_cache.py", "just/extract_leaves.py",
                "just/lean_environment.py", "just/toolchain.py")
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


CONFIGURATION = (
    "Cargo.toml", "Cargo.lock", "rust-toolchain", "rust-toolchain.toml",
    "lean/lake-manifest.json", "just/gate.py",
)
CARGO_CONFIG = ("config", "config.toml")


def _add_path(digest, name: bytes, file: Path, ancestors: frozenset[Path] = frozenset()) -> None:
    """Hash paths, including directory symlinks such as each crate's LICENSES."""
    mode = file.lstat().st_mode
    if stat.S_ISLNK(mode):
        _add(digest, name + b"/link", os.fsencode(os.readlink(file)))
        file = file.resolve(strict=True)
        mode = file.stat().st_mode
    if stat.S_ISDIR(mode):
        directory = file.resolve(strict=True)
        if directory in ancestors:
            raise ValueError(f"input directory cycle at {file}")
        _add(digest, name + b"/", b"")
        for child in sorted(directory.iterdir()):
            _add_path(digest, name + b"/" + os.fsencode(child.name), child, ancestors | {directory})
    elif stat.S_ISREG(mode):
        # Some standard-library archives are large. Frame the bytes just
        # like _add, but avoid holding the whole archive in memory.
        with file.open("rb") as stream:
            size = os.fstat(stream.fileno()).st_size
            digest.update(len(name).to_bytes(8, "little") + name + size.to_bytes(8, "little"))
            actual = 0
            while chunk := stream.read(256 * 1024):
                digest.update(chunk)
                actual += len(chunk)
            if actual != size:
                raise ValueError(f"extraction input changed size while reading: {file}")
    else:
        raise ValueError(f"not a regular extraction input: {file}")


def _add_host_toolchain(digest, toolchain: Path, host: str) -> None:
    # The target libraries come from Miri, but host build scripts still
    # compile and link against the ordinary rustup standard library.
    rustlib = toolchain / "lib" / "rustlib"
    for component in ("rustc", "rust-std"):
        manifest = rustlib / f"manifest-{component}-{host}"
        contents = manifest.read_text(encoding="utf-8")
        _add(digest, os.fsencode(manifest.name), contents.encode())
        for item in contents.splitlines():
            prefix, _, name = item.partition(":")
            if prefix not in {"dir", "file"}:
                raise ValueError(f"unknown rustup manifest entry: {item}")
            if not name.startswith(("bin/", "lib/", "libexec/")):
                continue  # installed docs and other non-compiler inputs
            _add_path(digest, b"host/" + os.fsencode(name), toolchain / name)


def _add_config(digest, name: bytes, file: Path) -> None:
    try:
        content = b"present\0" + file.read_bytes()
    except FileNotFoundError:
        # A broken symlink is not the same input as a nonexistent file.
        if file.is_symlink():
            raise
        content = b"absent"
    _add(digest, name, content)


def _add_cargo_config(digest, name: bytes, file: Path) -> None:
    import tomllib

    try:
        contents = file.read_bytes()
    except FileNotFoundError:
        _add_config(digest, name, file)
        return
    config = tomllib.loads(contents.decode())
    if "include" in config or "rustc" in config.get("build", {}):
        # Don't guess the input closure for additional configuration files
        # or a compiler different from the one in the pinned toolchain.
        raise ValueError(f"additional Cargo inputs in {file}")
    _add(digest, name, b"present\0" + contents)


def _run(command: list[str], environment: dict[str, str], cwd: Path | None = None) -> str:
    return subprocess.run(
        command, cwd=cwd or ROOT, env=environment, check=True, capture_output=True, text=True, timeout=5
    ).stdout


class Fingerprints:
    """Computes fingerprints for one gate run; `None` means run the check."""

    def __init__(self, environment: dict[str, str]):
        self.environment = environment
        self.cargo = "cargo"
        self.shared = self._shared()

    def _shared(self) -> bytes | None:
        """The inputs every extraction shares: tools, toolchain, configuration."""
        try:
            digest = hashlib.sha256(VERSION)
            path = self.environment.get("PATH")
            charon = shutil.which("charon", path=path)
            aeneas = shutil.which("aeneas", path=path)
            if (charon is None or aeneas is None or toolchain_problem(path) is not None
                    or any(key in self.environment for key in (
                        "CHARON_TOOLCHAIN_IS_IN_PATH", "RUSTC", "CARGO_BUILD_RUSTC",
                    ))):
                return None
            charon = Path(charon).resolve()
            driver = charon.parent / ("charon-driver" + charon.suffix)
            for binary in (charon, driver, Path(aeneas).resolve()):
                _add(digest, binary.name.encode(), binary.read_bytes())
            _add(digest, b"worktree", os.fsencode(ROOT))
            toolchain = Path(_run([str(charon), "toolchain-path"], self.environment).strip())
            suffix = ".exe" if os.name == "nt" else ""
            rustc = toolchain / "bin" / ("rustc" + suffix)
            cargo = toolchain / "bin" / ("cargo" + suffix)
            rustc_version = _run([str(rustc), "-vV"], self.environment)
            _add(digest, b"rustc-version", rustc_version.encode())
            _add(digest, b"cargo-version", _run([str(cargo), "-vV"], self.environment).encode())
            _add_path(digest, b"cargo", cargo)
            self.cargo = str(cargo)
            # Fingerprint the standard libraries Charon loads without running
            # `charon print-sysroot`: that can build an uncached Miri sysroot.
            version = _run([str(charon), "toolchain-version"], self.environment).strip()
            host = next(line.removeprefix("host: ") for line in rustc_version.splitlines()
                        if line.startswith("host: "))
            home = Path(self.environment.get("HOME", Path.home()))
            charon_cache = Path(self.environment.get("CHARON_CACHE_DIR", home / ".cache" / "charon"))
            miri = charon_cache / "miri-sysroot" / version
            if override := self.environment.get("CHARON_MIRI_SYSROOTS"):
                miri = Path(override)
            if not miri.is_absolute():
                return None
            miri_lib = miri / "lib" / "rustlib" / host / "lib"
            if not miri_lib.is_dir():
                return None  # Cargo/Charon must establish the sysroot first.
            _add_host_toolchain(digest, toolchain, host)
            _add_path(digest, b"miri-sysroot", miri_lib)
            _add(digest, b"miri-path", os.fsencode(miri_lib))
            for name in CONFIGURATION:
                _add_config(digest, name.encode(), ROOT / name)
            home = Path(self.environment.get("CARGO_HOME", Path.home() / ".cargo"))
            if not home.is_absolute():
                return None  # relative to the extracted package, not this process
            for i, directory in enumerate((home, *(p / ".cargo" for p in (ROOT, *ROOT.parents)))):
                for name in CARGO_CONFIG:
                    _add_cargo_config(digest, f"cargo-config:{i}:{name}".encode(), directory / name)
            for name, value in sorted(self.environment.items()):
                _add(digest, name.encode(), value.encode())
            return digest.digest()
        except (OSError, ValueError, KeyError, TypeError, RuntimeError, StopIteration, subprocess.SubprocessError):
            return None

    def _graph(self, cwd: Path) -> dict | None:
        try:
            metadata = json.loads(_run(
                [self.cargo, "metadata", "--format-version", "1", "--locked", "--offline"],
                self.environment, cwd,
            ))
            packages = {package["id"]: package for package in metadata["packages"]}
            nodes = {node["id"]: node for node in metadata["resolve"]["nodes"]}
        except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError):
            return None
        return {"packages": packages, "nodes": nodes}

    def _crate_directories(self, name: str) -> list[Path] | None:
        """The extracted package and its transitive normal/build dependencies."""
        # Cargo also reads .cargo/config next to the selected manifest. Use
        # the same current directory as the actual extraction when resolving.
        graph = self._graph(ROOT / "crates" / name.removeprefix("verin-"))
        if graph is None:
            return None
        packages, nodes = graph["packages"], graph["nodes"]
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
            directories.append(Path(package["manifest_path"]).parent)
        return sorted(directories)

    def of(self, step: str) -> str | None:
        if self.shared is None or step not in EXTRACTIONS:
            return None
        package, _, _ = EXTRACTIONS[step]
        try:
            directories = self._crate_directories(package)
            if directories is None:
                return None
            workspace = [directory.relative_to(ROOT) for directory in directories
                         if directory.is_relative_to(ROOT)]
            if not workspace:
                return None
            listed = subprocess.run(
                ["git", "ls-files", "-z", "--cached", "--others", "--", *workspace],
                cwd=ROOT, check=True, capture_output=True,
            ).stdout
            digest = hashlib.sha256(self.shared)
            _add(digest, b"step", step.encode())
            for directory in (ROOT / "crates", ROOT / "crates" / package.removeprefix("verin-")):
                for name in CARGO_CONFIG:
                    config = directory / ".cargo" / name
                    _add_cargo_config(digest, str(config.relative_to(ROOT)).encode(), config)
            generated = [os.fsencode(path) for path in extraction_files(step)]
            for name in sorted(set(listed.split(b"\0")) - {b""}) + generated:
                _add_path(digest, name, ROOT / os.fsdecode(name))
            # Cargo.lock pins downloads but Cargo reads the unpacked sources.
            # Include those bytes, and any patched dependency outside ROOT.
            for directory in directories:
                if not directory.is_relative_to(ROOT):
                    _add_path(digest, os.fsencode(directory), directory)
            return digest.hexdigest()
        except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError):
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
