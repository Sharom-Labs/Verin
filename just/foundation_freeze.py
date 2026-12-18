# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Check the reviewed Git trees of the frozen foundation crates."""

import argparse
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CRATES = tuple(f"crates/{name}" for name in ("execution", "arithmetic", "kernel"))
PIN = "just/foundation-freeze.json"

# One reviewed transition needs exhaustive matches for the new in-process
# Value variant. Allow only these exact adapter changes, not the paths in
# general. Later kernel repins use the ordinary single-crate rule again.
KERNEL = "crates/kernel"
CALLBACK_TRANSITION = (
    "daad7de74606d128247c9dfe2b481e578387c6be",
    "b923404642cfebf580bc5caa074c20129cc6891f",
)
CALLBACK_ADAPTERS = {
    "crates/c/src/values.rs": (
        "5d7827b32651f7fffd3c9ce0aa66682d370987a5", "d9018f92c5c94ad12dc75fc61260b14620b904b8",
    ),
    "crates/format/src/steps.rs": (
        "2b56a51b59c4f215475bb46d7f96c40aab36ca51", "670a0d72aecbc202d6b3f7d7820ee81ff0688a4e",
    ),
    "crates/python/src/conversion.rs": (
        "169ac2fba20c5b9dd7b195898ca1494a1c72f41e", "93046642e00e7774cc2e00b93e9ae23a9275c053",
    ),
}


def git(root: Path, *args: str, check: bool = True) -> str:
    result = subprocess.run(["git", *args], cwd=root, text=True, capture_output=True, check=check)
    return result.stdout.strip() if result.returncode == 0 else ""


def problem(root: Path, base: str) -> str | None:
    dirty = git(root, "status", "--porcelain", "--untracked-files=all", "--", PIN, *CRATES)
    if dirty:
        return f"commit the foundation and its pin before gating:\n{dirty}"
    pins = json.loads((root / PIN).read_text(encoding="utf-8"))
    actual = {path: git(root, "rev-parse", f"HEAD:{path}") for path in CRATES}
    if pins != actual:
        paths = sorted(path for path in pins.keys() | actual.keys() if pins.get(path) != actual.get(path))
        return f"frozen foundation changed: {', '.join(paths)}; review and repin in a dedicated landing"
    previous = git(root, "show", f"{base}:{PIN}", check=False)
    if not previous or (old := json.loads(previous)) == pins:
        return None  # first adoption, or an ordinary landing outside the foundation
    repinned = [path for path in CRATES if old.get(path) != pins[path]]
    if len(repinned) != 1:
        return "repin one foundation crate in a dedicated landing, without unrelated changes"
    crate = repinned[0]
    allowed = {PIN, "Cargo.lock", "Cargo.toml"}
    if crate == KERNEL and (old[KERNEL], pins[KERNEL]) == CALLBACK_TRANSITION:
        for path, transition in CALLBACK_ADAPTERS.items():
            blobs = tuple(git(root, "rev-parse", "--verify", f"{rev}:{path}", check=False)
                          for rev in (base, "HEAD"))
            if blobs != transition or git(root, "status", "--porcelain", "--", path):
                return f"the callback repin requires exactly the reviewed adapter change at {path}"
        allowed.update(CALLBACK_ADAPTERS)
        allowed.update({"just/foundation_freeze.py", "just/tests/test_foundation_freeze.py"})
    changed = git(root, "diff", "--name-only", "--no-renames", base, "HEAD").splitlines()
    if any(path not in allowed and not path.startswith(f"{crate}/") for path in changed):
        return "repin one foundation crate in a dedicated landing, without unrelated changes"
    return None


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", help="the commit or tree the gate compares against")
    args = parser.parse_args()
    if message := problem(ROOT, args.base):
        raise SystemExit(message)


if __name__ == "__main__":
    main()
