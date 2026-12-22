"""``Matrix``: its constructor, ``Matrix.identity`` and ``Matrix.zeros``, and
its operators. ``*`` is the matrix product (or a scalar times every entry);
there is no ``@``. The operations themselves are generated methods.
"""

from verin import _verin
from verin._operations.linear_algebra import LinearAlgebraVectorMethods
from verin._verin import Expression, Matrix, Symbol


def _matrix(cls: type, rows: "Matrix | list[list[object]]", *, entry_domain=None) -> Matrix:
    if not isinstance(rows, Expression):
        rows = [list(row) for row in rows]
    return _verin.call("matrix", rows, entry_domain)


def _identity(size: int) -> Matrix:
    """The identity matrix of this size."""
    return _verin.call("identity_matrix", size)


def _zeros(rows: int, columns: int) -> Matrix:
    """The matrix of zeros with this shape."""
    return _verin.call("zero_matrix", rows, columns)


def _multiply(self: Matrix, other: object) -> object:
    return _verin.call("matrix_multiply", self, other)


def _multiply_right(self: Matrix, other: object) -> object:
    return _verin.call("matrix_multiply", other, self)


def _add(self: Matrix, other: object) -> object:
    return _verin.call("matrix_add", self, other)


def _subtract(self: Matrix, other: object) -> object:
    return _verin.call("matrix_add", self, _verin.call("matrix_multiply", -1, other))


def _negate(self: Matrix) -> object:
    return _verin.call("matrix_multiply", -1, self)


def _power(self: Matrix, exponent: int, modulo: None = None) -> Expression:
    if modulo is not None:
        return NotImplemented
    return self.matrix_power(exponent)


def _item(self: Matrix, index: "tuple[int, int]") -> object:
    row, column = index
    return _verin.call("entry", self, row, column)


# A native constructor must return its own class, so it is set here.
Matrix.__new__ = staticmethod(_matrix)  # type: ignore[method-assign]
Matrix.identity = staticmethod(_identity)  # type: ignore[attr-defined]
Matrix.zeros = staticmethod(_zeros)  # type: ignore[attr-defined]
Matrix.__mul__ = _multiply  # type: ignore[method-assign]
Matrix.__rmul__ = _multiply_right  # type: ignore[method-assign]
Matrix.__add__ = _add  # type: ignore[method-assign]
Matrix.__sub__ = _subtract  # type: ignore[method-assign]
Matrix.__neg__ = _negate  # type: ignore[method-assign]
def _symbol_item(self: Symbol, index: int | tuple[int, int]) -> object:
    if isinstance(index, tuple):
        row, column = index
        return _verin.call("entry", self, row, column)
    return LinearAlgebraVectorMethods.__getitem__(self, index)


Symbol.__getitem__ = _symbol_item
Matrix.__pow__ = _power  # type: ignore[method-assign]
Matrix.__getitem__ = _item  # type: ignore[method-assign]

__all__ = ["Matrix"]
