from collections.abc import Iterator
from datetime import timedelta
from verin._reports import Step

from typing import Generic, TypeVar

from verin._verin import Expression

_T = TypeVar("_T", bound=Expression, covariant=True)

class LazyExpression(Expression, Generic[_T]):
    def __iter__(self) -> Iterator[Step]: ...
    def describe(self, *, budget: timedelta | dict[str, int | timedelta] | None = None) -> tuple[Step, ...]: ...
    def evaluate(self) -> _T: ...
