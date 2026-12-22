"""Python observation protocols for the declared spectral result classes."""

from operator import index

from verin import _verin


def _length(self):
    return _verin.call("sequence.len", self)


def _prefix(self, count):
    return _verin.call("sequence.prefix", self, count)


def _getitem(self, item):
    if isinstance(item, slice):
        # The common prefix queries need not compute the sequence length.
        if (
            item.stop is not None
            and item.stop >= 0
            and (item.start is None or item.start >= 0)
            and (item.step is None or item.step > 0)
        ):
            return _prefix(self, item.stop)[item]
        start, stop, step = item.indices(len(self))
        positions = range(start, stop, step)
        if not positions:
            return []
        terms = _prefix(self, max(positions[0], positions[-1]) + 1)
        return [terms[i] for i in positions]
    i = index(item)
    if i < 0:
        i += len(self)
    if i < 0:
        raise IndexError("mathematical sequence index out of range")
    prefix = _prefix(self, i + 1)
    if i >= len(prefix):
        raise IndexError("mathematical sequence index out of range")
    return prefix[i]


def _iterate(self):
    i = 0
    while True:
        try:
            value = self[i]
        except IndexError:
            return
        yield value
        i += 1


def _eigen_factors(self):
    return iter((self.V, self.D))


def _jordan_factors(self):
    return iter((self.P, self.J))


def _only_case(self):
    return (self,)


def _restrict_case(self, condition):
    return self.assume(condition)


def _solve(self, right_side, *, budget=None):
    return _verin.call("decomposition.solve", self, right_side, budget=budget)


def install(sequence, subspace, decomposition, eigen, jordan):
    for result in (subspace, decomposition):
        result.cases = property(_only_case)
        result.generic = property(lambda self: self)
        result.when = _restrict_case
    decomposition.solve = _solve
    eigen.kind = property(lambda self: "eigen")
    jordan.kind = property(lambda self: "jordan")
    sequence.__len__ = _length
    sequence.__getitem__ = _getitem
    sequence.__iter__ = _iterate
    eigen.V = eigen.eigenvector_matrix
    eigen.D = eigen.diagonal_matrix
    eigen.__iter__ = _eigen_factors
    jordan.P = property(lambda self: _verin.call("jordan.p", self))
    jordan.J = property(lambda self: _verin.call("jordan.j", self))
    jordan.__iter__ = _jordan_factors
