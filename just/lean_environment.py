"""Local Lake options for Verin's tooling, not for downstream projects."""

from pathlib import Path


def artifact_cache(environment: dict[str, str]) -> dict[str, str]:
    result = environment.copy()
    result.setdefault("LAKE_ARTIFACT_CACHE", "true")
    result.setdefault("LAKE_CACHE_DIR", str(Path.home() / ".cache" / "verin-lake"))
    # Lean replay launches Lean directly with LEAN_PATH from `lake env`.
    # Leave the .oleans in the workspace, not only in Lake's object store.
    result.setdefault("LAKE_RESTORE_ARTIFACTS", "true")
    return result
