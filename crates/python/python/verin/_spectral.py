"""Python observation protocols for the declared spectral result classes."""

from operator import index


def _length(self):
    return self.math_sequence_length()


def _getitem(self, item):
    if isinstance(item, slice):
        # The common prefix queries need not compute the sequence length.
        if (
            item.stop is not None
            and item.stop >= 0
            and (item.start is None or item.start >= 0)
            and (item.step is None or item.step > 0)
        ):
            return self.math_sequence_prefix(item.stop)[item]
        start, stop, step = item.indices(len(self))
        positions = range(start, stop, step)
        if not positions:
            return []
        terms = self.math_sequence_prefix(max(positions[0], positions[-1]) + 1)
        return [terms[i] for i in positions]
    i = index(item)
    if i < 0:
        i += len(self)
    if i < 0:
        raise IndexError("mathematical sequence index out of range")
    prefix = self.math_sequence_prefix(i + 1)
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


def install(sequence, subspace, decomposition, eigen, jordan):
    for result in (subspace, decomposition):
        result.cases = property(_only_case)
        result.generic = property(lambda self: self)
        result.when = _restrict_case
    decomposition.evidence = property(lambda self: None)
    decomposition.solve = decomposition.decomposition_solve
    eigen.kind = property(lambda self: "eigen")
    jordan.kind = property(lambda self: "jordan")
    sequence.__len__ = _length
    sequence.__getitem__ = _getitem
    sequence.__iter__ = _iterate
    eigen.V = eigen.eigenvector_matrix
    eigen.D = eigen.diagonal_matrix
    eigen.__iter__ = _eigen_factors
    jordan.P = jordan.jordan_p
    jordan.J = jordan.jordan_j
    jordan.__iter__ = _jordan_factors
