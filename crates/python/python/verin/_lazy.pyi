from typing import Generic, TypeVar

from verin._verin import Expression

_T = TypeVar("_T", bound=Expression, covariant=True)

class LazyExpression(Expression, Generic[_T]):
    def evaluate(self) -> _T: ...
