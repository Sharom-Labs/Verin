"""Saving and loading work, and the disk cache.

```python
from cedar import Symbol, load, save
x = Symbol("x")
F = (x + 1) ** 2
report = save("work.cedar")        # every Cedar variable in this scope
F2, = load("work.cedar").unpack("F")
```
"""

from __future__ import annotations

import os
import sys
from collections.abc import Iterator, Mapping
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any

from cedar import _cedar
from cedar._cedar import Expression, Workspace, use_cache

__all__ = ["CacheStatus", "SaveReport", "SavedWork", "cache_status", "load", "save", "use_cache"]


@dataclass(frozen=True)
class SaveReport:
    """What a save captured, what it skipped and why, and how many cache
    entries it carried (and left out for size)."""

    path: str
    captured: tuple[str, ...]
    skipped: dict[str, str] = field(default_factory=dict)
    cache_entries: int = 0
    cache_entries_left_out: int = 0

    def __str__(self) -> str:
        text = f"saved {', '.join(self.captured) or 'nothing'} to {self.path}"
        if self.skipped:
            reasons = "; ".join(f"{name} ({why})" for name, why in self.skipped.items())
            text += f"; skipped {reasons}"
        return text


class SavedWork(Mapping[str, Any]):
    """A loaded save file: a read-only mapping from names to values.

    ``work["F"]``, ``work.unpack("F", "eq")`` (always a tuple),
    ``work.names``, ``work.engine_version``, and ``work.date``.
    """

    __slots__ = ("_values", "engine_version", "date", "cache_entries", "cache_entries_imported")

    def __init__(
        self,
        values: dict[str, Any],
        engine_version: str,
        date: datetime,
        cache_entries: int,
        cache_entries_imported: int,
    ) -> None:
        self._values = values
        self.engine_version = engine_version
        self.date = date
        self.cache_entries = cache_entries
        self.cache_entries_imported = cache_entries_imported

    def __getitem__(self, name: str) -> Any:
        try:
            return self._values[name]
        except KeyError:
            raise KeyError(_missing(name, self._values)) from None

    def __iter__(self) -> Iterator[str]:
        return iter(self._values)

    def __len__(self) -> int:
        return len(self._values)

    @property
    def names(self) -> tuple[str, ...]:
        return tuple(self._values)

    def unpack(self, *names: str) -> tuple[Any, ...]:
        """The values saved under ``names``, as a tuple (even for one name)."""
        return tuple(self[name] for name in names)

    def __repr__(self) -> str:
        return (
            f"SavedWork({', '.join(self._values)}; engine {self.engine_version}, "
            f"saved {self.date:%Y-%m-%d %H:%M} UTC)"
        )


def _missing(name: str, values: Mapping[str, Any]) -> str:
    import difflib

    close = difflib.get_close_matches(name, list(values), n=3)
    if close:
        return f"nothing is saved under '{name}'; did you mean {' or '.join(map(repr, close))}?"
    return f"nothing is saved under '{name}'; saved: {', '.join(values) or 'nothing'}"


@dataclass(frozen=True)
class CacheStatus:
    """Whether results are cached on disk, and if not, why."""

    state: str
    directory: str | None
    reason: str | None
    hits: int
    misses: int
    writes: int

    @property
    def active(self) -> bool:
        return self.state == "active"

    def __str__(self) -> str:
        if self.active:
            return (
                f"caching in {self.directory} ({self.hits} hits, {self.misses} misses, "
                f"{self.writes} writes)"
            )
        return f"{self.state}: {self.reason}"


def cache_status() -> CacheStatus:
    """Whether results are cached on disk, where, and if not, why."""
    return CacheStatus(*_cedar._cache_status())


_SCALARS = (bool, int, str, type(None))


def _why_not(value: Any) -> str | None:
    """Why ``value`` cannot be saved, or ``None`` if it can."""
    if isinstance(value, (Expression, *_SCALARS)):
        return None
    if isinstance(value, (list, tuple)):
        for item in value:
            if (why := _why_not(item)) is not None:
                return why
        return None
    if isinstance(value, dict):
        for key, item in value.items():
            for part in (key, item):
                if (why := _why_not(part)) is not None:
                    return why
        return None
    return f"contains a {type(value).__name__}"


def _has_expression(value: Any) -> bool:
    if isinstance(value, Expression):
        return True
    if isinstance(value, (list, tuple)):
        return any(_has_expression(item) for item in value)
    if isinstance(value, dict):
        return any(_has_expression(k) or _has_expression(v) for k, v in value.items())
    return False


def _save(
    path: str | os.PathLike[str],
    workspace: Workspace | None,
    labels: dict[str, Any],
    include_cache: bool,
    frame_depth: int,
) -> SaveReport:
    skipped: dict[str, str] = {}
    if labels:
        chosen = dict(labels)
    else:
        frame = sys._getframe(frame_depth)
        chosen = {}
        for name, value in frame.f_locals.items():
            if name.startswith("_") or not _has_expression(value):
                continue
            chosen[name] = value
    names: list[str] = []
    values: list[Any] = []
    for name, value in chosen.items():
        why = _why_not(value)
        if why is not None:
            if labels:
                raise TypeError(f"cannot save '{name}': it {why}")
            skipped[name] = why
            continue
        names.append(name)
        values.append(value)
    if workspace is None:
        data, entries, left_out = _save_values(names, values, include_cache, skipped, bool(labels))
    else:
        with workspace:
            data, entries, left_out = _save_values(
                names, values, include_cache, skipped, bool(labels)
            )
    target = os.fspath(path)
    temporary = f"{target}.{os.getpid()}.tmp"
    with open(temporary, "wb") as file:
        file.write(data)
    os.replace(temporary, target)
    return SaveReport(target, tuple(names), skipped, entries, left_out)


def _save_values(
    names: list[str],
    values: list[Any],
    include_cache: bool,
    skipped: dict[str, str],
    explicit: bool,
) -> tuple[bytes, int, int]:
    """Saves the values, skipping (when found by inspection) those that
    belong to another workspace."""
    from cedar.errors import WorkspaceMismatch

    while True:
        try:
            return _cedar._save(names, values, include_cache)
        except WorkspaceMismatch:
            if explicit:
                raise
            # Find the culprit one value at a time and leave it out.
            for index, value in enumerate(values):
                try:
                    _cedar._save([names[index]], [value], False)
                except WorkspaceMismatch:
                    skipped[names[index]] = "belongs to another workspace"
                    del names[index], values[index]
                    break
            else:
                raise


def save(
    path: str | os.PathLike[str], *, include_cache: bool = True, **labels: Any
) -> SaveReport:
    """Saves Cedar values to ``path`` from the current workspace.

    With no labels, saves every Cedar variable in the calling scope (and
    plain lists, tuples, and dictionaries of them) by name, and reports
    what it captured and skipped. ``save(path, label=value)`` selects or
    renames. The cache entries this workspace produced go along unless
    ``include_cache=False``; other engine builds ignore them.
    """
    return _save(path, None, labels, include_cache, 2)


def _workspace_save(
    self: Workspace, path: str | os.PathLike[str], *, include_cache: bool = True, **labels: Any
) -> SaveReport:
    return _save(path, self, labels, include_cache, 2)


_workspace_save.__doc__ = save.__doc__.replace("the current workspace", "this workspace")  # type: ignore[union-attr]
_workspace_save.__name__ = "save"
_workspace_save.__qualname__ = "Workspace.save"


def load(path: str | os.PathLike[str], *, merge: bool = False) -> SavedWork:
    """Loads a save file as a read-only mapping.

    Values load into a fresh workspace, unless ``merge=True`` loads them
    into the current one (a symbol defined differently there raises
    ``NameConflict``). Loading never runs code.
    """
    with open(path, "rb") as file:
        data = file.read()
    names, values, version, seconds, carried, imported = _cedar._load(data, merge)
    date = datetime.fromtimestamp(seconds, tz=timezone.utc)
    return SavedWork(dict(zip(names, values)), version, date, carried, imported)
