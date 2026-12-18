"""Matrices from Python: the constructor, operators, generated methods, and
guards in results. The mathematics is tested in Rust
(crates/linear-algebra/tests)."""

import pytest

from verin import Expression, Matrix, ShapeMismatch, SingularMatrix, Symbol


def test_matrices_have_their_own_class():
    m = Matrix([[1, 2], [3, 4]])
    assert type(m) is Matrix
    assert isinstance(m, Expression)
    assert [str(d) for d in m.shape()] == ["2", "2"]
    assert str(m[1, 0]) == "3"


def test_determinant():
    assert str(Matrix([[1, 2], [3, 4]]).determinant()) == "-2"


def test_inverse_round_trip():
    m = Matrix([[1, 2], [3, 4]])
    inverse = m.inverse()
    assert str(inverse) == "matrix((-2, 1), (3/2, -1/2))"
    assert m * inverse == Matrix.identity(2)


def test_symbolic_inverse_carries_the_determinant_guard():
    a, b, c, d = (Symbol(name) for name in "abcd")
    inverse = Matrix([[a, b], [c, d]]).inverse()
    assert str(inverse).endswith("(-b·c + a·d ≠ 0)")


def test_singular_matrices_raise():
    with pytest.raises(SingularMatrix):
        Matrix([[1, 2], [2, 4]]).inverse()


def test_linear_solve():
    solution = Matrix([[1, 2], [3, 4]]).linear_solve(Matrix([[5], [6]]))
    assert str(solution) == "matrix((-4,), (9/2,))"


def test_operators():
    m = Matrix([[1, 2], [3, 4]])
    assert str(m + m) == "matrix((2, 4), (6, 8))"
    assert str(2 * m) == "matrix((2, 4), (6, 8))"
    assert str(m - m) == "matrix((0, 0), (0, 0))"
    with pytest.raises(ShapeMismatch):
        m * Matrix([[1, 2, 3]])


def test_rank_null_space_and_row_reduce():
    m = Matrix([[1, 2, 3], [2, 4, 6]])
    assert m.rank() == 1
    assert [str(v) for v in m.null_space()] == [
        "matrix((-2,), (1,), (0,))",
        "matrix((-3,), (0,), (1,))",
    ]
    assert str(m.row_reduce()) == "matrix((1, 2, 3), (0, 0, 0))"
    assert m.pivot_columns() == [0]


def test_characteristic_polynomial():
    x = Symbol("x")
    assert str(Matrix([[1, 2], [3, 4]]).characteristic_polynomial(x)) == "x² - 5·x - 2"


def test_matrix_symbols_check_shape_before_forcing():
    from verin import Integer, Naturals, Reals
    m = Symbol("rows", domain=Naturals)
    a = Symbol("symA", domain=Reals**(m, 2))
    b = Symbol("symB", domain=Reals**(2, m))
    assert (a*b).shape() == [m, m]
    assert (b*a).shape() == [Integer(2), Integer(2)]
    assert (a*b).inverse().shape() == [m, m]
    assert (a*b).inverse()*a == (a*b).linear_solve(a)
    assert a[0, 1].element_of(Reals).always() is True
    symA, symB = a, b
    assert eval(repr(a[0, 1])) == a[0, 1]
    assert eval(repr((a*b).inverse())) == (a*b).inverse()
    with pytest.raises(ShapeMismatch):
        a.inverse()
    with pytest.raises(ShapeMismatch):
        a*a
    with pytest.raises(ShapeMismatch):
        Matrix([[1, 2]]).determinant()


def test_pending_matrix_observations_and_shortcuts():
    from verin import Integer, LazyExpression, exp
    m = Matrix([[1, 2], [0, 1]])
    v = Matrix([[1], [1]])
    inverse = m.inverse()
    assert isinstance(inverse, Matrix) and isinstance(inverse, LazyExpression)
    assert inverse.is_deferred
    assert inverse*v == m.linear_solve(v)
    assert inverse.inverse() == m
    assert inverse.determinant() == Integer(1)
    assert hash(inverse) == hash(Matrix([[1, -2], [0, 1]]))
    assert not inverse.is_deferred
    assert eval(repr(inverse)) == inverse
    power = m**7
    assert power[0, 1] == Integer(14) and power.is_deferred
    n = Matrix([[0, 2], [0, 0]])
    assert exp(n)*v == m*v
    assert exp(n).determinant() == Integer(1)
    assert exp(n).inverse() == exp(-n)


def test_determinant_comparisons_need_more_than_one_zero_residue():
    d = Matrix([[65537, 0], [0, 1]]).determinant()
    assert d.equal_to(0).always() is False
    d = Matrix([[2, 3], [4, 6]]).determinant()
    assert d.equal_to(0).always() is True
    d = Matrix([[-8, 1], [2, 5]]).determinant()
    assert (d < 0).always() is True
    assert (d > -100).always() is True
