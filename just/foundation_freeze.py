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
    changed = git(root, "diff", "--name-only", "--no-renames", base, "HEAD").splitlines()
    if len(repinned) != 1 or any(
        path not in {PIN, "Cargo.lock", "Cargo.toml"} and not path.startswith(f"{repinned[0]}/")
        for path in changed
    ):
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
