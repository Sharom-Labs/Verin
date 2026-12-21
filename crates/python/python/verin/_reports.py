"""Views of diagnostic records returned by declared operations."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field
from functools import partial, update_wrapper
from typing import TYPE_CHECKING, Callable

if TYPE_CHECKING:
    from verin import Expression


@dataclass(frozen=True)
class Evidence:
    level: str
    scope: str
    method: str
    seconds: float


def _evidence(record) -> Evidence | None:
    if record is None:
        return None
    level, scope, method, nanos = record
    return Evidence(level, scope, method, nanos / 1e9)


@dataclass(frozen=True)
class Step:
    method: str
    rule: str | None
    before: Expression | None
    after: Expression | None
    size_before: int | None
    size_after: int | None
    seconds: float | None
    accepted: bool
    conditions: tuple[Expression, ...]
    evidence: Evidence | None

    _checker: Callable[[], str] | None = field(default=None, init=False, repr=False, compare=False)

    def check(self) -> str:
        """Check this step without changing the recorded computation."""
        return self._checker() if self._checker is not None else "unsupported"


def _recorded_step(*args):
    *fields, checker = args
    step = Step(*fields)
    object.__setattr__(step, "_checker", checker)
    return step


@dataclass(frozen=True)
class _Certificate:
    kind: str
    version: int
    claim: Expression
    payload: tuple[Expression, ...]
    cites: tuple[str, ...]


def _recorded_certificate(fields):
    fields = dict(fields)
    fields["payload"] = tuple(fields["payload"])
    fields["cites"] = tuple(fields["cites"])
    return _Certificate(**fields)


class _RecordedSteps(Sequence[Step]):
    def __init__(self, steps):
        self._steps = tuple(steps)

    def __len__(self):
        return len(self._steps)

    def __getitem__(self, index):
        if isinstance(index, slice):
            return _RecordedSteps(self._steps[index])
        return self._steps[index]

    def first_refuted(self) -> int | None:
        """The index of the first refuted step, or None if none is refuted."""
        from verin._verin import _first_refuted

        return _first_refuted([step._checker for step in self._steps])


class _Steps(Sequence[Step]):
    def __init__(self, records):
        self._records = records

    def __len__(self):
        return len(self._records)

    def __getitem__(self, index):
        if isinstance(index, slice):
            return _Steps(self._records[index])
        method, rule, before, after, size_before, size_after, nanos, accepted, conditions, proof = self._records[index]
        return Step(method, rule, before, after, size_before, size_after, nanos / 1e9, accepted, tuple(conditions), _evidence(proof))


class Report:
    """An operation's result and diagnostic steps, with optional evidence."""

    def __init__(self, result, steps, nanos, budget_exhausted, proof):
        self.result: Expression = result
        self.steps: Sequence[Step] = _Steps(steps)
        self.seconds: float = nanos / 1e9
        self.budget_exhausted: bool = budget_exhausted
        self.evidence: Evidence | None = _evidence(proof)


class with_report:
    """Bind a declared operation and its report variant to one receiver."""

    def __init__(self, call, report):
        self._call = call
        self.report = report
        update_wrapper(self, call)

    def __call__(self, *args, **kwargs):
        return self._call(*args, **kwargs)

    def with_options(self, **options):
        """Bind keyword defaults for the next call or report."""
        return type(self)(partial(self._call, **options), partial(self.report, **options))

    def __get__(self, instance, owner=None):
        if instance is None:
            return self
        call = partial(self._call, instance)
        bound = self._call.__get__(instance, owner)
        update_wrapper(call, bound)
        # Lazy is a behavior of the bound operation, not function metadata.
        if (lazy := getattr(bound, "lazy", None)) is not None:
            call.lazy = lazy
        call.report = partial(self.report, instance)

        def with_options(**options):
            return self.with_options(**options).__get__(instance, owner)

        call.with_options = with_options
        return call
