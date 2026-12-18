# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Rename the project in this Git worktree, preserving local edits.

Run `just rename-verin`, then regenerate the Lean models (`just extract-*`),
Lean audit (`just lean-theorems`) and API bindings (`just generate`). Run
`just rename-verin --check` to detect unfinished source moves or regeneration.
No files outside the worktree and no ignored build outputs are touched.
Temporary lane migration: keep this tool until the orchestrator confirms
that the other lanes have merged the renamed main.
"""

import argparse
import errno
import os
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent

# Identifiers (including embedded prefixes), product names, and paths share
# these spellings. Match once; replacement text is never rescanned.
SPELLINGS = {"cedar": "verin", "Cedar": "Verin", "CEDAR": "VERIN"}
# Existing state and lock keys are shared by the still-unrenamed lanes. In
# particular, changing the extraction lock now would allow concurrent builds.
SHARED_STATE = (
    "cedar-gate-history",
    "cedar-gate-landing.json",
    "cedar-test-baselines",
    "cedar-{name}.lock",
    "cedar-extract.lock",
)
# Historical evidence, vendor payloads, and copyright attributions are not
# editable prose. The OSR notice itself is our prose, not vendored rules.
EXCLUDED_FILES = {
    "just/rename_verin.py",
    "benchmarks/references.json",
    "LICENSES/BSD-3-Clause.txt",
    "LICENSES/MIT.txt",
}
EXCLUDED_TREES = ("docs/measurements/", "crates/osr/data/")
REWRITE_EXCEPTIONS = {"crates/osr/data/NOTICE.md"}
OLD_WORKSPACE_CRATE = Path("crates/cedar")
# Exact wire-magic spellings that do not contain the contiguous name. These
# are a product marker, not checksum data or a payload/layout version.
ENCODED_NAMES = {
    "crates/format/src/lib.rs": {
        r"[0x89, b'C', b'E', b'D', b'A', b'R', b'\r', b'\n']": r'*b"\x89VERIN\r\n"',
    },
    "docs/design/formats.md": {"89 43 45 44 41 52 0D 0A": "89 56 45 52 49 4E 0D 0A"},
}
# Move these modules to Verin but do not rewrite their contents. The actual
# five generators replace them from the renamed Rust crates. The hand-written
# Checking/Loop.lean intentionally is not in this list.
GENERATED_MODELS = {
    "Arithmetic/Model.lean": "extract-arithmetic",
    "Polynomials/Model.lean": "extract-polynomials",
    "Elementary/Model.lean": "extract-elementary",
    "Translation/Model.lean": "extract-lean-translation",
    "Checking/Gaussian.lean": "extract-checking",
}
MATCH = re.compile(
    "|".join(map(re.escape, (*SHARED_STATE, *SPELLINGS))), re.ASCII
)
UNMAPPED = re.compile(r"cedar", re.IGNORECASE | re.ASCII)


def rewrite(text: str) -> str:
    return MATCH.sub(lambda m: SPELLINGS.get(m[0], m[0]), text)


def remaining(text: str) -> bool:
    """Still has an obsolete spelling outside the declared exceptions."""
    visible = MATCH.sub(lambda m: m[0] if m[0] in SPELLINGS else "", text)
    return UNMAPPED.search(visible) is not None


def generated_step(path: str) -> str | None:
    if path.startswith("lean/Verin/Extracted/"):
        return GENERATED_MODELS.get(path.removeprefix("lean/Verin/Extracted/"))
    return None


def excluded(path: str) -> bool:
    return path not in REWRITE_EXCEPTIONS and (
        path in EXCLUDED_FILES or path.startswith(EXCLUDED_TREES)
    )


def git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", *args], cwd=root)


def inventory(root: Path) -> list[str]:
    if git(root, "ls-files", "--unmerged", "-z"):
        raise ValueError("resolve unmerged index entries first")
    output = git(root, "ls-files", "--cached", "--others", "--exclude-standard", "-z")
    return sorted({os.fsdecode(name) for name in output.split(b"\0") if name})


@dataclass(frozen=True)
class Change:
    old: Path
    new: Path
    contents: bytes | None


def source_parents(root: Path, path: Path):
    for parent in path.parents:
        if parent == root:
            break
        yield parent


def plan(root: Path) -> tuple[list[Change], list[str], set[Path]]:
    changes = []
    pending = []
    old_dirs = {root / OLD_WORKSPACE_CRATE}
    paths: dict[str, str] = {}
    for name in inventory(root):
        old = root.joinpath(*PurePosixPath(name).parts)
        dst = name if excluded(name) else rewrite(name)
        new = root.joinpath(*PurePosixPath(dst).parts)
        if old != new:
            new_parents = set(source_parents(root, new))
            old_dirs.update(p for p in source_parents(root, old) if p not in new_parents)
        if not old.exists() and not old.is_symlink():
            # Cached old paths remain listed until a lane stages its rename.
            if (step := generated_step(dst)) and not new.is_file():
                pending.append(f"{dst}: missing; regenerate with `just {step}`")
            continue
        key = dst.casefold()
        if key in paths and paths[key] != name:
            raise ValueError(f"path collision: {paths[key]} and {name} both map to {dst}")
        paths[key] = name
        if excluded(name):
            continue
        if old.is_symlink():
            if old != new or remaining(os.readlink(old)):
                raise ValueError(f"rename this symlink explicitly: {name}")
            continue
        if any(parent.is_symlink() for path in (old, new) for parent in source_parents(root, path)):
            raise ValueError(f"refusing to traverse a directory symlink: {name} -> {dst}")
        if not old.is_file():
            raise ValueError(f"not a regular source file: {name}")
        if old != new and (new.exists() or new.is_symlink()):
            raise ValueError(f"destination already exists: {dst}")
        if old != new:
            for parent in source_parents(root, new):
                if parent.exists() and not parent.is_dir():
                    raise ValueError(f"destination parent is not a directory: {parent}")
        payload = old.read_bytes()
        contents = None
        if remaining(dst):
            raise ValueError(f"{dst}: unmapped spelling in path")
        if dst in ENCODED_NAMES or re.search(rb"cedar", payload, re.IGNORECASE):
            try:
                text = payload.decode("utf-8")
            except UnicodeDecodeError as error:
                raise ValueError(f"{name}: binary with old spelling; review explicitly") from error
            if step := generated_step(dst):
                if remaining(text):
                    pending.append(f"{dst}: regenerate with `just {step}`")
            else:
                updated = rewrite(text)
                for old_name, new_name in ENCODED_NAMES.get(dst, {}).items():
                    updated = updated.replace(old_name, new_name)
                if remaining(updated):
                    raise ValueError(f"{dst}: unmapped spelling in text")
                if updated != text:
                    contents = updated.encode("utf-8")
        if old != new or contents is not None:
            changes.append(Change(old, new, contents))
    return changes, pending, old_dirs


def prune_empty_dirs(root: Path, old_dirs: set[Path]) -> None:
    # An empty old crate would still match Cargo's `crates/*` workspace glob.
    # Never remove untracked/ignored content or directories leading to it.
    for directory in sorted(old_dirs, key=lambda p: (-len(p.parts), p.as_posix())):
        if directory.is_symlink() or any(p.is_symlink() for p in source_parents(root, directory)):
            continue
        try:
            directory.rmdir()
        except OSError as error:
            if error.errno not in (errno.ENOENT, errno.ENOTEMPTY, errno.EEXIST):
                raise


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check without changing any files")
    args = parser.parse_args()
    try:
        changes, pending, old_dirs = plan(ROOT)
        if args.check:
            for change in changes:
                old, new = (path.relative_to(ROOT) for path in (change.old, change.new))
                print(f"{old} -> {new}" if old != new else f"{old}: old spelling")
        else:
            # Plan and check collisions before any writes, using byte I/O so
            # line endings and existing file mode bits survive unchanged.
            for change in changes:
                if change.old != change.new:
                    change.new.parent.mkdir(parents=True, exist_ok=True)
                    change.old.rename(change.new)
                if change.contents is not None:
                    change.new.write_bytes(change.contents)
            prune_empty_dirs(ROOT, old_dirs)
            print(f"Renamed {sum(c.old != c.new for c in changes)} paths; "
                  f"rewrote {sum(c.contents is not None for c in changes)} files.")
        obsolete_crate = ROOT / OLD_WORKSPACE_CRATE
        if obsolete_crate.exists() or obsolete_crate.is_symlink():
            message = f"{OLD_WORKSPACE_CRATE}: old directory still matches the Cargo workspace glob"
            if not args.check:
                raise ValueError(message + "; move any remaining local files out of it")
            pending.append(message)
        for item in pending:
            print(item)
        if not changes and not pending:
            print("Verin rename is complete.")
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"rename-verin: {error}", file=sys.stderr)
        return 1
    return int(args.check and bool(changes or pending))


if __name__ == "__main__":
    sys.exit(main())
