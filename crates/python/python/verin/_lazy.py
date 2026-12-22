"""The common type of deferred values, including pending matrices."""

from abc import ABCMeta

from verin import _verin


class LazyExpression(_verin.Expression, metaclass=ABCMeta):
    """A deferred expression. Iterate for steps, or call ``evaluate()`` for the result."""

    __slots__ = ()


LazyExpression.register(_verin._LazyExpression)
LazyExpression.register(_verin._LazyMatrix)
LazyExpression.register(_verin._LazySolution)
LazyExpression.register(_verin._LazySeriesExpansion)
LazyExpression.register(_verin._LazyRowReduction)
LazyExpression.register(_verin._LazySubspace)
