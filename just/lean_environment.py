# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Local Lake options for Verin's tooling, not for downstream projects."""

import hashlib
import shutil
import sys
from pathlib import Path


def default_cache() -> Path:
    return Path.home() / ".cache" / "verin-lake"


def lean_build_lock(project: Path) -> str:
    """Gates and nightly replay must not switch the same Lean checkout."""
    return "lean-build-" + hashlib.sha256(str(project.resolve()).encode()).hexdigest()[:12]


def artifact_cache(environment: dict[str, str]) -> dict[str, str]:
    result = environment.copy()
    result.setdefault("LAKE_ARTIFACT_CACHE", "true")
    result.setdefault("LAKE_NO_CACHE", "true")  # no remote prebuilt caches
    result.setdefault("LAKE_CACHE_DIR", str(default_cache()))
    # Lean replay launches Lean directly with LEAN_PATH from `lake env`.
    # Leave the .oleans in the workspace, not only in Lake's object store.
    result.setdefault("LAKE_RESTORE_ARTIFACTS", "true")
    return result


if __name__ == "__main__":
    if sys.argv[1:] != ["--prune"]:
        sys.exit("usage: lean_environment.py --prune (only while Lean builds are idle)")
    cache = default_cache()
    if cache.is_symlink():
        sys.exit(f"refusing to prune a symlink: {cache}")
    if cache.exists():
        shutil.rmtree(cache)
        print(f"Pruned {cache}")
    else:
        print(f"No shared cache at {cache}")
