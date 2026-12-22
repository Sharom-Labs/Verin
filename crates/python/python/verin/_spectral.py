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


def _cases(self):
    return tuple(_verin.call("matrix_cases", self))


def _restrict_case(self, condition):
    return _verin.call("matrix_when", self, condition)


def _solve(self, right_side, *, budget=None):
    return _verin.call("decomposition.solve", self, right_side, budget=budget)


def install(sequence, subspace, row_reduction, decomposition, eigen, jordan):
    for result in (_verin.Expression, sequence, subspace, row_reduction, decomposition):
        result.cases = property(_cases)
        result.condition = property(lambda self: _verin.call("matrix_condition", self))
        result.generic = property(lambda self: _verin.call("matrix_generic", self))
        result.when = _restrict_case
    subspace.basis = property(lambda self: _verin.call("basis", self))
    subspace.dimension = property(lambda self: _verin.call("dimension", self))
    subspace.contains = lambda self, vector: _verin.call("contains", self, vector)
    subspace.__len__ = lambda self: len(self.basis)
    subspace.__iter__ = lambda self: iter(self.basis)
    subspace.__getitem__ = lambda self, index: self.basis[index]
    row_reduction.matrix = property(lambda self: _verin.call("row_reduction.matrix", self))
    row_reduction.pivot_columns = property(lambda self: _verin.call("row_reduction.pivot_columns", self))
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


def _factor_property(letter, optional):
    def get(self):
        try:
            return _verin.call("decomposition.factor", self, letter)
        except ValueError as exc:
            if optional:
                raise AttributeError(str(exc)) from exc
            raise

    return property(get)


def _install_decomposition(cls, kind, letters, *, optional="", aliases=None):
    cls.kind = property(lambda self: kind)
    for letter in letters:
        setattr(cls, letter, _factor_property(letter, letter in optional))
    for alias, letter in (aliases or {}).items():
        setattr(cls, alias, getattr(cls, letter))

    def factors(self):
        for letter in letters:
            if letter in optional:
                value = getattr(self, letter, None)
                if value is not None:
                    yield value
            else:
                yield getattr(self, letter)

    cls.__iter__ = factors
