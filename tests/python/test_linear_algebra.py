"""Matrices from Python: the constructor, operators, generated methods, and
guards in results. The mathematics is tested in Rust
(crates/linear-algebra/tests)."""

import pytest

from verin import (
    Expression, Integer, InvalidArgument, Matrix, ShapeMismatch, SingularMatrix,
    SingularMatrixError, Subspace, Symbol, UndecidableComparison, Unknown, Vector,
)


def test_matrices_have_their_own_class():
    m = Matrix([[1, 2], [3, 4]])
    assert type(m) is Matrix
    assert isinstance(m, Expression)
    assert [str(d) for d in m.shape()] == ["2", "2"]
    assert str(m[1, 0]) == "3"


def test_determinant():
    a = Matrix([[1, 2], [3, 4]])
    assert str(a.det()) == "-2"
    from traceback import format_exception_only

    with pytest.raises(AttributeError, match="did you mean 'det'") as caught:
        a.determinant()
    rendered = "".join(format_exception_only(caught.value))
    assert rendered.casefold().count("did you mean") == 1


def test_inverse_round_trip():
    m = Matrix([[1, 2], [3, 4]])
    inverse = m.inverse()
    assert str(inverse) == "matrix((-2, 1), (3/2, -1/2))"
    assert m * inverse == Matrix.identity(2)
    assert inverse * Vector(5, 11) == Vector(1, 2)


def test_symbolic_inverse_carries_the_determinant_guard():
    a, b, c, d = (Symbol(name) for name in "abcd")
    inverse = Matrix([[a, b], [c, d]]).inverse()
    assert str(inverse).endswith("(-b·c + a·d ≠ 0)")


def test_singular_matrices_raise():
    with pytest.raises(SingularMatrixError):
        Matrix([[1, 2], [2, 4]]).inverse()


@pytest.mark.parametrize("root_index", [0, 1])
def test_inverse_rejects_exact_algebraic_singularity(root_index):
    x = Symbol("algebraic_x")
    a = (x**3 - x - 1).root_of(x, root_index)
    singular = Matrix([[a**2 - 1, 1], [1, a]])
    assert singular.det().evaluate() == Integer(0)
    assert singular.is_invertible() is False
    with pytest.raises(SingularMatrixError):
        singular.inverse().evaluate()

    # Increasing the bottom-right entry adds a²−1 = 1/a to the determinant.
    nonsingular = Matrix([[a**2 - 1, 1], [1, a + 1]])
    assert nonsingular.is_invertible() is not False
    nonsingular.inverse().evaluate()


@pytest.mark.parametrize("exponent", [None, -1, -2])
@pytest.mark.parametrize("second_pivot", [1, None])
def test_inverse_rejects_singularity_proved_by_the_matrix_condition(exponent, second_pivot):
    x = Symbol("inverse_x")
    y = Symbol("inverse_y") if second_pivot is None else second_pivot
    matrix = Matrix([[x, 0], [0, y]]).assume(x.equal_to(0))
    with pytest.raises(SingularMatrixError):
        (matrix.inverse() if exponent is None else matrix ** exponent).evaluate()


def test_invertibility_respects_conditions_on_the_matrix():
    x = Symbol("invertibility_x")
    a = Matrix([[x, 0], [0, 1]])
    assert a.is_invertible() is Unknown
    assert a.assume(x.not_equal_to(0)).is_invertible() is True
    assert a.assume(x.equal_to(0), refine=True).is_invertible() is False

    y = Symbol("invertibility_y")
    triangular = Matrix([[x, 1], [0, y]])
    assert triangular.assume(x.equal_to(0)).is_invertible() is False
    assert triangular.assume(x.not_equal_to(0)).is_invertible() is Unknown
    assert triangular.assume(x.not_equal_to(0) & y.not_equal_to(0)).is_invertible() is True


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
    assert m.rank() == Integer(1)
    space = m.null_space()
    assert len(space.basis) == 2
    for v in space.basis:
        assert isinstance(v, Vector)
        assert m * v == Vector(0, 0)
    assert str(m.row_reduce().matrix) == "matrix((1, 2, 3), (0, 0, 0))"
    assert m.pivot_columns() == [0]



def test_matrix_parameter_cases_specialize_rank_null_space_and_rank_decomposition():
    from verin import RankDecomposition, RowReduction

    x = Symbol("matrix_parameter_x")
    a = Matrix([[x, 0]])
    rank = a.rank()
    assert rank.substitute({x: 0}) == Integer(0)
    assert rank.substitute({x: 2}) == Integer(1)
    assert rank.when(x.equal_to(0)).substitute({x: 0}) == Integer(0)
    space = a.null_space()
    reduction = a.row_reduce()
    factors = a.decomposition("rank")
    assert isinstance(space, Subspace)
    assert isinstance(reduction, RowReduction)
    assert isinstance(factors, RankDecomposition)
    for answer in (rank, space, reduction, factors):
        assert len(answer.cases) == 2
        assert answer.generic.condition.substitute({x: 2}).always() is True
        assert answer.generic.condition.substitute({x: 0}).always() is False
    with pytest.raises(ShapeMismatch, match="cases"):
        _ = space.basis
    with pytest.raises(ShapeMismatch, match="cases"):
        _ = reduction.matrix
    with pytest.raises(ShapeMismatch, match="cases"):
        _ = factors.C
    zero = x.equal_to(0)
    assert len(space.when(zero).basis) == 2
    assert reduction.when(zero).pivot_columns == []
    assert factors.when(zero).C.shape()[1].substitute({x: 0}) == Integer(0)
    assert space.generic.contains(Vector(0, 1)).always() is True


def test_a_system_that_is_solvable_for_special_parameters_is_not_called_inconsistent():
    from verin import Undefined

    x = Symbol("consistency_parameter")
    a = Matrix([[1], [1]])
    with pytest.raises(Undefined, match="generic values"):
        a.linear_solve(Matrix([[x], [1]])).evaluate()
    with pytest.raises(Undefined, match="inconsistent"):
        a.linear_solve(Matrix([[2], [1]])).evaluate()
    assert a.linear_solve(Matrix([[1], [1]])).evaluate() == Matrix([[1]])


def test_matrix_axes_return_ordered_vectors():
    a = Matrix([[1, 2, 3], [4, 5, 6]])
    assert a.row(1) == Vector(4, 5, 6)
    assert a.column(2) == Vector(3, 6)
    assert Matrix.zeros(2, 0).row(1) == Vector()
    assert Matrix.zeros(0, 2).column(1) == Vector()
    for project, index in ((a.row, 2), (a.column, 3), (a.row, -1)):
        with pytest.raises(InvalidArgument, match="index"):
            project(index)


@pytest.mark.parametrize("axis, index, coordinates", [
    ("row", 1, ((1, 0), (1, 1), (1, 2))),
    ("column", 2, ((0, 2), (1, 2))),
])
def test_matrix_symbol_axes_return_ordered_vectors(axis, index, coordinates):
    from verin import Reals

    a = Symbol("A", domain=Reals**(2, 3))
    assert getattr(a, axis)(index) == Vector(*(a[i, j] for i, j in coordinates))
    with pytest.raises(InvalidArgument, match="index"):
        getattr(a, axis)(index + 1)


@pytest.mark.parametrize(
    ("axis", "generator", "outside"),
    [("row_space", (1, 2, 3), (0, 1, 0)), ("column_space", (1, 2), (0, 1))],
)
def test_row_and_column_spans_have_their_own_ambient_dimensions(axis, generator, outside):
    a = Matrix([[1, 2, 3], [2, 4, 6]])
    space = getattr(a, axis)()
    assert isinstance(space, Subspace)
    assert len(space.cases) == 1
    assert space.dimension == Integer(1)
    (v,) = space.basis
    assert isinstance(v, Vector)
    assert v.dimension == Integer(len(generator))
    assert space.contains(2 * Vector(*generator)).always() is True
    assert space.contains(Vector(*outside)).always() is False
    with pytest.raises(InvalidArgument, match="ambient dimension"):
        space.contains(Vector(1))


@pytest.mark.parametrize(("axis", "unit"), [("row_space", (1, 0, 0)), ("column_space", (0, 1))])
def test_spans_keep_rank_dropping_cases(axis, unit):
    x = Symbol("span_parameter_x")
    a = Matrix([[0, x, 0], [x, 0, 0]])
    space = getattr(a, axis)()
    assert len(space.cases) == 2
    with pytest.raises(ShapeMismatch, match="cases"):
        _ = space.basis
    assert space.generic.contains(Vector(*unit)).substitute({x: 2}).always() is True
    zero = space.when(x.equal_to(0))
    assert zero.dimension.substitute({x: 0}) == Integer(0)
    assert zero.basis == []
    assert zero.contains(Vector(*unit)).substitute({x: 0}).always() is False


@pytest.mark.parametrize("pivoting", ["partial", "full", "rook"])
def test_symbolic_lu_reconstructs_at_a_zero_or_nonzero_pivot(pivoting):
    x = Symbol("lu_parameter_x")
    a = Matrix([[x, 1], [1, 0]])
    d = a.decomposition("lu", pivoting=pivoting)
    for value in [0, 2]:
        numeric = {x: value}
        factors = [f.substitute(numeric) for f in d.when(x.equal_to(value))]
        p, lower, upper, *rest = factors
        product = p * lower * upper
        if rest:
            product *= rest[0]
        assert product == a.substitute(numeric)


@pytest.mark.parametrize("kind", ["qr", "hessenberg"])
def test_symbolic_orthogonal_decomposition_selects_restarts(kind):
    from verin import HessenbergDecomposition, QRDecomposition, Reals

    x = Symbol("orthogonal_parameter_x", domain=Reals)
    if kind == "qr":
        a = Matrix([[x, 0], [0, 1]])
        cls = QRDecomposition
    else:
        a = Matrix([[1, 0, 0], [0, 2, 0], [x, 0, 3]])
        cls = HessenbergDecomposition
    d = a.decomposition(kind)
    assert isinstance(d, cls)
    assert d.kind == kind
    assert len(d.cases) == 2
    assert d.generic.condition.substitute({x: 0}).always() is False
    with pytest.raises(ShapeMismatch, match="cases"):
        _ = d.Q
    for value in [0, -2]:
        location = {x: value}
        q, form = (f.substitute(location) for f in d.when(x.equal_to(value)))
        assert q.transpose() * q == Matrix.identity(2 if kind == "qr" else 3)
        if kind == "qr":
            assert q * form == a.substitute(location)
            assert form[1, 0] == Integer(0)
            assert form[0, 0] == Integer(abs(value))
        else:
            assert a.substitute(location) * q == q * form
            assert form[2, 0] == Integer(0)


def test_symbolic_eigenspaces_observe_the_colliding_root_case():
    from verin import NotDiagonalizableError

    x = Symbol("eigenspace_parameter_x")
    a = Matrix([[x, 1], [0, 0]])
    spaces = a.eigenvectors()
    assert len(spaces.cases) == 2
    assert spaces.generic.condition.substitute({x: 2}).always() is True
    with pytest.raises(ShapeMismatch, match="cases"):
        len(spaces)
    repeated, = spaces.when(x.equal_to(0))[:]
    assert repeated.eigenvalue.equal_to(0).always() is True
    assert repeated.algebraic_multiplicity.equal_to(2).always() is True
    assert repeated.dimension.equal_to(1).always() is True

    eigen = a.decomposition("eigen")
    assert eigen.generic.condition.substitute({x: 0}).always() is False
    with pytest.raises(NotDiagonalizableError):
        eigen.when(x.equal_to(0))
    jordan = a.decomposition("jordan")
    assert len(jordan.cases) == 2
    for value in (0, 2):
        p, j = (f.substitute({x: value}) for f in jordan.when(x.equal_to(value)))
        assert a.substitute({x: value}) * p == p * j
        assert p.rank() == Integer(2)
        assert j[0, 1] == Integer(int(value == 0))


def test_symbolic_diagonal_singular_factors_keep_the_zero_case():
    from verin import Reals

    x = Symbol("singular_parameter_x", domain=Reals)
    a = Matrix([[x, 0], [0, 1]])
    svd = a.decomposition("svd")
    polar = a.decomposition("polar")
    assert len(svd.cases) == 3
    assert len(polar.cases) == 2
    for value in (0, -2):
        condition = x.equal_to(value)
        selected = {x: value}
        u, s, v = (f.substitute(selected) for f in svd.when(condition))
        assert u * s * v.transpose() == a.substitute(selected)
        assert s[0, 0] == Integer(max(abs(value), 1))
        u, p = (f.substitute(selected) for f in polar.when(condition))
        assert u * p == a.substitute(selected)
        assert u[0, 0] == Integer(0 if value == 0 else -1)


def test_symbolic_integer_form_can_be_observed_at_an_exact_specialization():
    x = Symbol("smith_parameter_x")
    a = Matrix([[x, 0], [0, 6]])
    d = a.decomposition("smith")
    condition = x.equal_to(4)
    u, s, v = (f.substitute({x: 4}) for f in d.when(condition))
    assert u * a.substitute({x: 4}) * v == s
    assert s == Matrix([[2, 0], [0, 12]])


def test_symbolic_cholesky_only_answers_where_positive_definite():
    from verin import Reals, Undefined

    x = Symbol("cholesky_parameter_x", domain=Reals)
    a = Matrix([[x, 0], [0, 1]])
    d = a.decomposition("cholesky")
    good = d.when(x.equal_to(4)).L.substitute({x: 4})
    assert good * good.transpose() == a.substitute({x: 4})
    with pytest.raises(Undefined):
        d.when(x.equal_to(-1))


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
        Matrix([[1, 2]]).det()


def test_abstract_matrix_invertibility_uses_its_shape():
    from verin import Reals

    assert Symbol("abstract_square", domain=Reals**(2, 2)).is_invertible() is Unknown
    assert Symbol("abstract_rectangle", domain=Reals**(2, 3)).is_invertible() is False


@pytest.mark.parametrize("rows, inner, columns, expected", [
    (2, 2, 2, Unknown),  # Square shape alone does not prove invertibility.
    (2, 1, 2, False),    # The product has rank at most one.
    (2, 2, 3, False),    # No two-sided inverse for a nonsquare matrix.
])
def test_abstract_product_invertibility_uses_shape_and_rank_bound(rows, inner, columns, expected):
    from verin import Reals

    a = Symbol(f"abstract_invertibility_left_{rows}_{inner}", domain=Reals**(rows, inner))
    b = Symbol(f"abstract_invertibility_right_{inner}_{columns}", domain=Reals**(inner, columns))
    product = a * b
    assert product.is_invertible() is expected
    if rows == columns and inner < rows:
        with pytest.raises(SingularMatrixError):
            product.inverse().evaluate()


def test_pending_matrix_observations_and_shortcuts():
    from verin import Integer, LazyExpression, exp
    m = Matrix([[1, 2], [0, 1]])
    v = Matrix([[1], [1]])
    inverse = m.inverse()
    assert isinstance(inverse, Matrix) and isinstance(inverse, LazyExpression)
    assert inverse.is_deferred
    assert inverse*v == m.linear_solve(v)
    assert inverse.is_deferred
    assert inverse.inverse() == m
    assert inverse.is_deferred
    assert inverse.det() == Integer(1)
    assert inverse.is_deferred
    assert hash(inverse) == hash(Matrix([[1, -2], [0, 1]]))
    assert not inverse.is_deferred
    assert eval(repr(inverse)) == inverse
    power = m**7
    assert power[0, 1] == Integer(14) and power.is_deferred
    n = Matrix([[0, 2], [0, 0]])
    assert exp(n)*v == m*v
    assert exp(n).det() == Integer(1)
    assert exp(n).inverse() == exp(-n)


def test_plain_number_comparisons_of_determinants_do_not_guess():
    x = Symbol("x")
    assert Matrix([[2, 3], [4, 6]]).det() == 0
    assert Matrix([[65537, 0], [0, 1]]).det() != 0
    with pytest.raises(UndecidableComparison):
        Matrix([[x, 0], [0, 1]]).det() == 0


def test_determinant_comparisons_need_more_than_one_zero_residue():
    d = Matrix([[65537, 0], [0, 1]]).det()
    assert d.equal_to(0).always() is False
    d = Matrix([[2, 3], [4, 6]]).det()
    assert d.equal_to(0).always() is True
    d = Matrix([[-8, 1], [2, 5]]).det()
    assert (d < 0).always() is True
    assert (d > -100).always() is True



@pytest.mark.parametrize("diagonal", [(2, -3, 5), (-2, -3, 5), (2, 0, 5)])
@pytest.mark.parametrize("denominators", [(1, 1, 1), (2, 11, 7)])
def test_triangular_determinant_comparisons_do_not_force(diagonal, denominators):
    from verin import Rational

    a, b, c = [Rational(n, d) for n, d in zip(diagonal, denominators)]
    determinant = Matrix([[a, 30, 3], [0, b, 40], [0, 0, c]]).det()
    target = a * b * c
    assert determinant.equal_to(target).always() is True
    assert (determinant < target + 1).always() is True
    assert (determinant < target - 1).always() is False
    assert determinant.is_deferred


def test_strict_inverse_preflight_reduces_the_determinant_in_the_field():
    from verin import FiniteField

    field = FiniteField(5)
    a = Matrix([[2, 1], [1, 3]], entry_domain=field)
    with pytest.raises(SingularMatrix):
        a.inverse()
    with pytest.raises(SingularMatrix):
        a ** -2
    assert Matrix([[2]], entry_domain=field).inverse().evaluate() == Matrix([[3]], entry_domain=field)


def test_matrix_subspace_membership_uses_the_entry_ring():
    from verin import FiniteField

    a = Matrix([[1, 2], [2, 4]], entry_domain=FiniteField(5))
    for space in (a.row_space(), a.column_space()):
        assert space.contains(Vector(3, 1)).always() is True
        assert space.contains(Vector(1, 0)).always() is False
    kernel = a.null_space()
    assert kernel.contains(Vector(3, 1)).always() is True
    assert a * Vector(3, 1) == Vector(0, 0)


def test_rectangular_lazy_echelon_keeps_shape_and_entry_ring():
    from verin import FiniteField, Integer

    field = FiniteField(5)
    a = Matrix([[1, 2, 3], [2, 4, 1]], entry_domain=field)
    reduced = a.echelon_form.lazy()
    assert reduced.shape() == [Integer(2), Integer(3)]
    assert reduced.is_deferred
    expected = Matrix([[1, 2, 3], [0, 0, 0]], entry_domain=field)
    assert reduced.evaluate() == expected

@pytest.mark.parametrize("prime,k", [(2, 3), (3, -2), (5, 8), (11, -17)])
def test_explicit_finite_field_matrix_arithmetic(prime, k):
    from verin import FiniteField, Integer

    f = FiniteField(prime)
    a = Matrix([[k, k+1], [1, -k]], entry_domain=f)
    b = Matrix([[1, k], [k, 2]], entry_domain=f)
    expected = [[2*k+k*k, k*k+2*k+2], [1-k*k, -k]]
    product = a * b
    assert product == Matrix(expected, entry_domain=f)
    assert product[0, 0] == Integer(expected[0][0] % prime)
    assert a + b == Matrix([[k+1, 2*k+1], [k+1, 2-k]], entry_domain=f)
    assert a.det() == Integer((-k*k-k-1) % prime)
    assert product.transpose() == b.transpose() * a.transpose()
    assert eval(repr(a)) == a


def test_matrix_entry_domain_stays_with_the_value():
    from verin import FiniteField, Integers, InvalidArgument, PolynomialRing, Rationals

    f = FiniteField(5)
    a = Matrix([[2, 0], [0, 1]], entry_domain=f)
    identity = Matrix(Matrix.identity(2), entry_domain=f)
    assert a * a.inverse() == identity
    assert a**-1 == a.inverse()
    assert a.linear_solve(identity) == a.inverse()
    assert a.row_reduce().matrix == identity
    assert a.transpose().rank() == Integer(2)
    with pytest.raises(InvalidArgument, match="Matrix\\(M, entry_domain="):
        a + Matrix.identity(2)
    with pytest.raises(InvalidArgument, match="Matrix\\(M, entry_domain="):
        a * Matrix(identity, entry_domain=FiniteField(3))
    with pytest.raises(InvalidArgument, match="determinant is 1 or -1"):
        Matrix([[2]], entry_domain=Integers).inverse()
    ring, x, y = PolynomialRing("x", "y", coefficient_domain=Rationals)
    triangular = Matrix([[1, x+y], [0, 1]], entry_domain=ring)
    assert triangular * triangular.inverse() == Matrix(Matrix.identity(2), entry_domain=ring)



@pytest.mark.parametrize("domain, entry, expected", [
    ("integers", 2, False),
    ("integers", -1, True),
    ("finite_field", 5, False),
    ("finite_field", 2, True),
])
def test_entry_ring_invertibility_requires_a_unit(domain, entry, expected):
    from verin import FiniteField, Integers

    ring = Integers if domain == "integers" else FiniteField(5)
    assert Matrix([[entry]], entry_domain=ring).is_invertible() is expected


def test_polynomial_ring_invertibility_allows_nondiagonal_parameters():
    from verin import PolynomialRing, Rationals

    ring, x, y = PolynomialRing("x", "y", coefficient_domain=Rationals)
    assert Matrix([[1, x+y], [0, 1]], entry_domain=ring).is_invertible() is True


@pytest.mark.parametrize("domain", ["F3", "Integers", "Rationals", "Reals", "Complexes"])
def test_strict_characteristic_polynomial_keeps_its_coefficient_domain(domain):
    import verin
    from verin import FiniteField, PolynomialRing, Integer, settings

    f = FiniteField(3) if domain == "F3" else getattr(verin, domain)
    a = Matrix([[2, 0], [0, 2]], entry_domain=f)
    ring, t = PolynomialRing("char_t", coefficient_domain=f)
    variable = Symbol("char_t")
    with settings(recording=True) as cfg:
        polynomial = a.characteristic_polynomial(variable)
        if domain in {"Integers", "Rationals"}:
            certificate, level = cfg.recording.certify(polynomial)
            assert certificate.kind == "characteristic_polynomial"
            assert level == "verin_proved"
    assert polynomial.ring == ring
    # The same defining polynomial reduces in characteristic three.
    assert polynomial == (t - 2)**2
    assert polynomial(2) == Integer(0)
    assert a.characteristic_polynomial(2) == Integer(0)

    base, x, y = PolynomialRing("x", "y", coefficient_domain=f)
    enlarged, X, Y, T = PolynomialRing("x", "y", "char_t", coefficient_domain=f)
    symbolic = Matrix([[x + y]], entry_domain=base)
    polynomial = symbolic.characteristic_polynomial(Symbol("char_t"))
    assert polynomial.ring == enlarged
    assert polynomial == T-X-Y


def test_formal_characteristic_polynomial_supports_exact_root_queries():
    from verin import Rational, Rationals, settings

    t = Symbol("formal_characteristic_root")
    half = Rational(1, 2)
    polynomial = Matrix([[half, 0], [0, half]], entry_domain=Rationals).characteristic_polynomial(t)
    assert polynomial.real_roots(t) == [half, half]
    with settings(recording=True) as cfg:
        indexed = polynomial.root_of(t, 1)
        certificate, level = cfg.recording.certify(indexed)
    assert indexed == half
    assert certificate.kind == "root_isolation"
    assert level == "verin_proved"


def test_formal_characteristic_roots_do_not_lift_finite_field_coefficients():
    from verin import FiniteField

    t = Symbol("finite_field_characteristic_root")
    polynomial = Matrix([[2, 0], [0, 2]], entry_domain=FiniteField(3)).characteristic_polynomial(t)
    with pytest.raises(InvalidArgument, match="rational coefficients"):
        polynomial.real_roots(t)


@pytest.mark.parametrize("n,sign", [(2, 1), (2, -1), (3, 1), (3, -1)])
def test_definite_determinant_sign_uses_congruence_without_forcing(n, sign):
    from verin import Integer

    # A = sign * L L^T, with L triangular and diagonal 1. These matrices
    # need not be diagonally dominant; the determinant is independently ±1.
    l = [[1, 0, 0], [3, 1, 0], [2, 2, 1]]
    a = Matrix([[sign * sum(l[i][k] * l[j][k] for k in range(n)) for j in range(n)] for i in range(n)])
    determinant = a.det()
    assert (determinant > 0).always() is (sign ** n > 0)
    assert (determinant < 0).always() is (sign ** n < 0)
    assert determinant.is_deferred
    assert determinant.evaluate() == Integer(sign ** n)


def test_duplicate_rows_certify_a_zero_determinant_without_forcing():
    determinant = Matrix([[2, 3], [2, 3]]).det()
    assert determinant.equal_to(0).always() is True
    assert determinant.is_deferred


@pytest.mark.parametrize("sign,k", [(-1, 1), (-1, 3), (1, 1), (1, 2)])
def test_matrix_exponential_propagates_on_an_invariant_plane(sign, k):
    from verin import cos, cosh, exp, sin, sinh

    # The third coordinate is outside the quadratic relation. The action
    # on the specified vector still belongs to the invariant plane.
    a = Matrix([[0, sign * k, 0], [k, 0, 0], [0, 0, 7]])
    b = Matrix([[1], [0], [0]])
    exponential = exp(a)
    expected = Matrix([[(cos if sign < 0 else cosh)(k)], [(sin if sign < 0 else sinh)(k)], [0]])
    assert exponential * b == expected
    assert exponential.is_deferred


def test_exact_matrix_spectrum_order_and_multiplicity():
    from verin import Integer, MathSequence, Rational

    a = Matrix([[-3, 0, 0], [0, Rational(1, 2), 1], [0, 0, Rational(1, 2)]])
    levels = a.eigenvalues(ordered="descending")
    assert isinstance(levels, MathSequence)
    assert len(levels) == 3
    assert levels[:2] == [Rational(1, 2), Rational(1, 2)]
    assert levels[-1] == Integer(-3)
    assert levels.minimum() == Integer(-3)
    assert levels.maximum() == Rational(1, 2)
    assert a.eigenvalues(nearest=-2)[:2] == [Integer(-3), Rational(1, 2)]
    assert a.eigenvalues(by="magnitude")[0] == Rational(1, 2)
    assert a.eigenvalues(nearest=0)[:3] == [Rational(1, 2), Rational(1, 2), Integer(-3)]
    with pytest.raises(ValueError, match="nearest"):
        a.eigenvalues(by="value", nearest=0)


def test_diagonalization_and_jordan_for_exact_rational_matrices():
    from verin import Eigenspace, Integer, NotDiagonalizableError, Unknown

    a = Matrix([[2, 1], [0, 3]])
    assert bool(a.is_diagonalizable())
    result = a.decomposition("eigen")
    assert (result.V, result.D) == tuple(result)
    v, d = result
    assert a * v == v * d
    assert v.rank() == Integer(2)

    a = Matrix([[2, 1], [0, 2]])
    assert not bool(a.is_diagonalizable())
    spaces = a.eigenvectors()
    assert len(spaces) == 1
    space = spaces[0]
    assert isinstance(space, Eigenspace)
    assert space.eigenvalue == Integer(2)
    assert space.algebraic_multiplicity == Integer(2)
    assert space.dimension == Integer(1)
    assert isinstance(space.basis[0], Vector)
    assert a * space.basis[0] == 2 * space.basis[0]
    assert space.contains(space.basis[0]).always() is True
    assert space.contains(Matrix([[0], [1]])).always() is False
    assert Matrix([[Symbol("spectral_t"), 1], [0, 0]]).is_diagonalizable() is Unknown
    with pytest.raises(NotDiagonalizableError):
        a.decomposition("eigen")
    form = a.decomposition("jordan")
    assert (form.P, form.J) == tuple(form)
    p, j = form
    right = Matrix([[5], [4]])
    assert a * form.solve(right) == right
    assert a * p == p * j
    assert p.rank() == Integer(2)


def test_membership_in_the_eigenspace_of_zero_keeps_the_vector_conditions():
    x = Symbol("eigenspace_membership_x")
    spaces = Matrix([[0, 0], [0, 1]]).eigenvectors()
    (kernel,) = [space for space in spaces if space.eigenvalue == Integer(0)]
    for vector, expected in ((Vector(1 / x, 0), True), (Vector(0, 1 / x), False)):
        assert kernel.contains(vector).substitute({x: 2}).always() is expected


def test_symbolic_eigenvalues_keep_order_and_algebraic_multiplicity():
    from verin import Reals

    x = Symbol("real_spectral_parameter", domain=Reals)
    a = Matrix([[x + 1, 0, 0], [0, x, 0], [0, 0, x]])
    levels = a.eigenvalues(ordered="descending", over=Reals)
    assert len(levels) == 3
    assert levels[:] == [x + 1, x, x]
    assert levels.minimum() == x
    assert levels.maximum() == x + 1
    spaces = a.eigenvectors().when(x.equal_to(2))[:]
    counts = {
        space.eigenvalue.substitute({x: 2}): space.algebraic_multiplicity.substitute({x: 2})
        for space in spaces
    }
    assert counts == {Integer(2): Integer(2), Integer(3): Integer(1)}


def test_generic_eigenspace_does_not_enumerate_specialized_pivots():
    from verin import settings

    # These nilpotent blocks share the only eigenvalue, zero, but their
    # ranks can drop independently. The generic kernel has one axis per block.
    n = 10
    parameters = [Symbol(f"eigengeneric_pivot_{i}") for i in range(n)]
    rows = [[0] * (2 * n) for _ in range(2 * n)]
    for i, parameter in enumerate(parameters):
        rows[2 * i][2 * i + 1] = parameter
    spaces = Matrix(rows).eigenvectors()
    with settings(time_limit=0.25):
        generic = spaces.generic
        assert len(generic) == 1
        assert len(generic[0].basis) == n


def test_symbolic_eigenvalue_order_declines_if_parameters_can_reverse_it():
    from verin import PrecisionNotReached, Reals

    x = Symbol("spectral_order_parameter", domain=Reals)
    levels = Matrix([[x, 0], [0, 0]]).eigenvalues()
    assert len(levels) == 2
    with pytest.raises(PrecisionNotReached, match="order"):
        levels[0]


@pytest.mark.parametrize(("offset", "lower", "expected"), [(0, 2, True), (1, -1, False), (0, None, None)])
def test_symbolic_quadratic_diagonalizability(offset, lower, expected):
    from verin import Unknown

    x = Symbol("diagonalizability_parameter")
    a = Matrix([[x + offset, 1], [x if lower is None else lower, x - offset]])
    assert a.is_diagonalizable() is (Unknown if expected is None else expected)


def test_spectral_orders_do_not_guess_for_nonreal_eigenvalues():
    from verin import ComplexInterval, I, Integer, Interval, NotDiagonalizableError, Reals

    a = Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 2]])
    with pytest.raises(ValueError, match="not real"):
        a.eigenvalues()[0]
    assert a.eigenvalues(over=Reals)[:] == [Integer(2)]
    with pytest.raises(NotDiagonalizableError, match="non-real"):
        a.decomposition("eigen", over=Reals)
    low, high, last = a.eigenvalues(by="real_part")[:3]
    assert low == high.conjugate()
    assert last == Integer(2)
    negative, real, positive = a.eigenvalues(by="imaginary_part")[:3]
    assert negative == positive.conjugate()
    assert negative.imaginary_part() == Integer(-1)
    assert positive.imaginary_part() == Integer(1)
    assert real == Integer(2)
    assert a.eigenvalues(nearest=I)[0] == positive
    upper_half = ComplexInterval(real=Interval(-1, 1), imaginary=Interval(0, 2, left_open=True))
    selected = a.eigenvalues(within=upper_half, by="magnitude")
    assert len(selected) == 1
    assert selected[:] == [positive]
    with pytest.raises(ValueError, match="not real"):
        a.eigenvalues(within=upper_half)[0]


@pytest.mark.parametrize("rectangle", [False, True])
def test_spectral_filter_applies_before_value_order_and_extrema(rectangle):
    from verin import ComplexInterval, Interval

    a = Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 2]])
    region = Interval(1, 3)
    if rectangle:
        region = ComplexInterval(real=region, imaginary=Interval(-1, 1))
    levels = a.eigenvalues(within=region, ordered="descending")
    assert len(levels) == 1
    assert levels[:] == [Integer(2)]
    assert levels.minimum() == levels.maximum() == Integer(2)


def test_exact_spectrum_can_be_filtered_by_an_open_interval():
    from verin import Integer, Interval

    a = Matrix([[1, 0, 0], [0, 2, 0], [0, 0, 3]])
    assert a.eigenvalues(within=Interval(1, 3, left_open=True))[:] == [Integer(2), Integer(3)]


@pytest.mark.parametrize("pivoting", [None, "partial", "full", "rook"])
def test_lu_reconstructs_and_solves_after_pivoting(pivoting):
    from verin import Integer, LUDecomposition

    a = Matrix([[0, 1, 9], [4, 0, 10], [0, 2, 0]])
    result = a.decomposition("lu", **({} if pivoting is None else {"pivoting": pivoting}))
    assert isinstance(result, LUDecomposition)
    factors = tuple(result)
    p, l, u = factors[:3]
    assert (p, l, u) == (result.permutation, result.lower, result.upper)
    assert p * p.transpose() == Matrix.identity(3)
    assert all(l[i, i] == Integer(1) for i in range(3))
    assert all(l[i, j] == u[j, i] == Integer(0) for i in range(3) for j in range(i + 1, 3))
    product = p * l * u
    if pivoting in ("full", "rook"):
        q = factors[3]
        assert q == result.Q and q != Matrix.identity(3)
        assert q * q.transpose() == Matrix.identity(3)
        product *= q
    else:
        assert len(factors) == 3
    assert product == a
    b = Matrix([[1, 3], [1, -2], [4, 0]])
    assert a * result.solve(b) == b


def test_decomposition_suggests_the_exact_kind_spelling():
    with pytest.raises(InvalidArgument, match=r'did you mean "cholesky"\?'):
        Matrix([[4]]).decomposition("choleski")


def test_lu_without_pivoting_rejects_a_required_swap():
    from verin import Rational, Undefined

    a = Matrix([[Rational(1, 2), 1, 3], [1, 0, 1]])
    p, l, u = a.decomposition("lu", pivoting="none")
    assert p == Matrix.identity(2)
    assert p * l * u == a
    with pytest.raises(Undefined, match="zero pivot"):
        Matrix([[0, 1], [1, 0]]).decomposition("lu", pivoting="none")


def test_ldl_reconstructs_and_solves_an_indefinite_matrix():
    from verin import LDLDecomposition, Undefined

    a = Matrix([[2, 4], [4, 1]])
    result = a.decomposition("ldl")
    assert isinstance(result, LDLDecomposition)
    l, d = result
    assert l * d * l.transpose() == a
    assert d == Matrix([[2, 0], [0, -7]])
    b = Matrix([[3], [1]])
    assert a * result.solve(b) == b
    with pytest.raises(Undefined, match="symmetric"):
        Matrix([[2, 3], [1, 2]]).decomposition("ldl")


def test_ldl_symmetric_pivoting_retains_permutation_and_indefinite_blocks():
    from verin import Integer

    a = Matrix([[0, 1, 7, 0], [1, 0, 0, 4], [7, 0, 0, 2], [0, 4, 2, 0]])
    result = a.decomposition("ldl", pivoting="full")
    p, l, d = result
    assert p != Matrix.identity(4)
    assert p * p.transpose() == Matrix.identity(4)
    assert d[0, 0] == Integer(0) and d[0, 1] == d[1, 0] == Integer(7)
    assert p * l * d * l.transpose() * p.transpose() == a
    b = Matrix([[3], [1], [4], [-2]])
    assert a * result.solve(b) == b


def test_rank_decomposition_keeps_rank_size_including_zero_rank():
    from verin import Integer, RankDecomposition

    for a, rank in ((Matrix([[1, 2, 3], [2, 4, 6]]), 1), (Matrix.zeros(2, 3), 0)):
        result = a.decomposition("rank")
        assert isinstance(result, RankDecomposition)
        c, f = result
        assert (c, f) == (result.C, result.F)
        assert c.shape() == [Integer(2), Integer(rank)]
        assert f.shape() == [Integer(rank), Integer(3)]
        assert f.transpose().transpose() == f
        assert c * f == a
    b = Matrix([[2], [4]])
    a = Matrix([[1, 2, 3], [2, 4, 6]])
    reconstructed = a * a.decomposition("rank").solve(b)
    assert all(reconstructed[i, 0].expand() == b[i, 0] for i in range(2))


@pytest.mark.parametrize("full", [False, True])
@pytest.mark.parametrize("pivoting", ["none", "column"])
def test_qr_exact_orthogonality_and_reconstruction(full, pivoting):
    from verin import QRDecomposition, Integer

    a = Matrix([[1, 3], [1, 0], [0, 1]])
    result = a.decomposition("qr", full=full, pivoting=pivoting)
    assert isinstance(result, QRDecomposition)
    q, r, *p = result
    assert (q, r) == (result.orthogonal, result.upper)
    assert q.transpose() * q == Matrix.identity(3 if full else 2)
    assert all(r[i, i].greater_than(0).always() is True for i in range(2))
    assert r[1, 0] == Integer(0)
    if pivoting == "column":
        assert p == [Matrix([[0, 1], [1, 0]])]
        assert a * p[0] == q * r
    else:
        assert not p
        assert q * r == a
    b = Matrix([[7], [1], [2]])
    assert a * result.solve(b) == b


def test_qr_completes_an_orthogonal_basis_for_dependent_columns():
    a = Matrix([[0, 1], [0, 2], [0, 3]])
    q, r = a.decomposition("qr")
    assert q.transpose() * q == Matrix.identity(2)
    assert q * r == a


@pytest.mark.parametrize("pivoting", ["none", "full"])
def test_cholesky_reconstructs_and_solves_with_exact_roots(pivoting):
    from verin import CholeskyDecomposition, Integer, sqrt

    a = Matrix([[2, 2], [2, 5]])
    result = a.decomposition("cholesky", pivoting=pivoting)
    assert isinstance(result, CholeskyDecomposition)
    l = result.L
    assert l[0, 1] == Integer(0)
    if pivoting == "full":
        p, lower = result
        assert lower == l
        assert p == Matrix([[0, 1], [1, 0]])
        assert p * l * l.transpose() * p.transpose() == a
    else:
        assert tuple(result) == (l,)
        assert l[0, 0] == sqrt(2)
        assert l * l.transpose() == a
    b = Matrix([[9], [6]])
    assert a * result.solve(b) == b


def test_cholesky_rejects_non_positive_definiteness_and_unused_options():
    from verin import Undefined

    a = Matrix([[2, 2], [2, 1]])
    with pytest.raises(Undefined, match="positive definite"):
        a.decomposition("cholesky")
    with pytest.raises(ValueError, match="full"):
        a.decomposition("rank", full=False)


@pytest.mark.parametrize(
    ("rows", "diagonal"),
    [([[6, 0], [0, 10]], (2, 30)), ([[0, -4, 8], [6, 0, 0]], (2, 12)),
     ([[0, -6, 12], [0, 4, -8], [0, 2, -4]], (2, 0, 0))],
)
def test_smith_invariant_factors_and_unimodular_reconstruction(rows, diagonal):
    from verin import Integer, SmithDecomposition

    a = Matrix(rows)
    result = a.decomposition("smith")
    assert isinstance(result, SmithDecomposition)
    u, s, v = result
    assert (u, s, v) == (result.U, result.S, result.V)
    assert u * a * v == s
    assert u.det().evaluate() in (Integer(1), Integer(-1))
    assert v.det().evaluate() in (Integer(1), Integer(-1))
    assert s == Matrix([
        [diagonal[i] if i == j else 0 for j in range(len(rows[0]))]
        for i in range(len(rows))
    ])


@pytest.mark.parametrize(("rows", "expected"), [
    ([[0, 4, 9], [0, -6, -12], [2, 5, 1]], [[2, 1, 1], [0, 2, 0], [0, 0, 3]]),
    ([[0, -8, 12], [0, 6, -9], [0, 0, 0]], [[0, 2, -3], [0, 0, 0], [0, 0, 0]]),
])
def test_row_hermite_positive_pivots_and_reduced_residues(rows, expected):
    from verin import HermiteDecomposition, Integer

    a = Matrix(rows)
    result = a.decomposition("hermite")
    assert isinstance(result, HermiteDecomposition)
    u, h = result
    assert (u, h) == (result.U, result.H)
    assert u * a == h == Matrix(expected)
    assert u.det().evaluate() in (Integer(1), Integer(-1))


@pytest.mark.parametrize("kind", ["smith", "hermite"])
def test_integer_normal_forms_solve_the_original_system(kind):
    from verin import Rational

    a = Matrix([[0, -4], [6, 10]])
    b = Matrix([[1], [2]])
    assert a * a.decomposition(kind).solve(b) == b
    with pytest.raises(ValueError, match="integer entries"):
        Matrix([[1, Rational(1, 2)]]).decomposition(kind)


@pytest.mark.parametrize("rows", [
    [[1, 2, 3], [3, 0, 1], [4, 2, 0]],
    [[2, 1, 1, 1], [0, 3, 0, 0], [0, 3, 1, 0], [0, 4, 0, 2]],
    [[4, 1, 1, 0], [1, 2, 0, 1], [1, 0, 2, -1], [0, 1, -1, 3]],
    [[4, 1, 1, 0], [1, 2, 0, 1], [1, 0, 3, -1], [0, 1, -1, 3]],
])
def test_hessenberg_exact_similarity_including_an_arnoldi_restart(rows):
    from verin import HessenbergDecomposition, Integer

    a = Matrix(rows)
    d = a.decomposition("hessenberg")
    assert isinstance(d, HessenbergDecomposition)
    q, h = d
    n = len(rows)
    assert (q, h) == (d.Q, d.H)
    assert q.transpose() * q == Matrix.identity(n)
    assert all(h[i, j] == Integer(0) for i in range(n) for j in range(i - 1))
    aq, qh = a * q, q * h
    assert all(aq[i, j].expand() == qh[i, j].expand() for i in range(n) for j in range(n))


@pytest.mark.parametrize("real", [False, True])
def test_schur_unitary_similarity_for_nonreal_spectrum(real):
    from verin import Complexes, Integer, Reals, SchurDecomposition

    a = Matrix([[0, -2], [2, 0]])
    d = a.decomposition("schur", over=Reals if real else Complexes)
    assert isinstance(d, SchurDecomposition)
    q, t = d
    assert (q, t) == (d.Q, d.T)
    adjoint = Matrix([[q[j, i].conjugate() for j in range(2)] for i in range(2)])
    assert adjoint * q == Matrix.identity(2)
    assert a * q == q * t
    if not real:
        assert t[1, 0] == Integer(0)
    else:
        assert t[0, 1] * t[1, 0] == Integer(-4)


@pytest.mark.parametrize("real", [False, True])
def test_symbolic_schur_of_lower_triangular_matrices(real):
    from verin import Complexes, Reals

    field = Reals if real else Complexes
    x = Symbol(f"schur_lower_x_{real}", domain=field)
    y = Symbol(f"schur_lower_y_{real}", domain=field)
    a = Matrix([[x, 0, 0], [1, y, 0], [y, x, x]])
    q, t = a.decomposition("schur", over=field)
    assert q.transpose() * q == Matrix.identity(3)
    assert a * q == q * t
    assert all(t[i, j] == Integer(0) for i in range(3) for j in range(i))


@pytest.mark.parametrize("a_rows, spectrum", [
    ([[2, 1, 1], [1, 2, 1], [1, 1, 2]], [1, 1, 4]),
    ([[10, -2, -4, 0], [-2, 10, 0, -4], [-4, 0, 10, -2], [0, -4, -2, 10]], [4, 8, 12, 16]),
])
def test_schur_of_symmetric_matrix_gives_orthonormal_eigenspaces(a_rows, spectrum):
    a = Matrix(a_rows)
    n = len(a_rows)
    q, t = a.decomposition("schur")
    assert q.transpose() * q == Matrix.identity(n)
    assert a * q == q * t
    assert all(t[i, j] == Integer(0) for i in range(n) for j in range(n) if i != j)
    diagonal = [t[i, i] for i in range(n)]
    assert all(diagonal.count(Integer(value)) == spectrum.count(value) for value in set(spectrum))


@pytest.mark.parametrize("side", ["left", "right"])
def test_positive_definite_matrix_is_its_own_positive_polar_factor(side):
    a = Matrix([[2, 1], [1, 2]])
    u, p = a.decomposition("polar", side=side)
    assert u == Matrix.identity(2)
    assert p == a


@pytest.mark.parametrize("full", [False, True])
@pytest.mark.parametrize("wide", [False, True])
def test_svd_rectangular_rank_deficient_bases_and_nonnegative_values(full, wide):
    from verin import Integer, SVDDecomposition, sqrt

    a = Matrix([[0, 1], [0, 1], [0, 0]])
    if wide:
        a = a.transpose()
    d = a.decomposition("svd", full=full)
    assert isinstance(d, SVDDecomposition)
    u, s, v = d
    assert (u, s, v) == (d.U, d.S, d.V)
    uc, vc = (2 if wide or not full else 3), (3 if wide and full else 2)
    assert u.transpose() * u == Matrix.identity(uc)
    assert v.transpose() * v == Matrix.identity(vc)
    assert s.shape() == [Integer(uc), Integer(vc)]
    assert s[0, 0] == sqrt(2) and s[1, 1] == Integer(0)
    assert u * s * v.transpose() == a


@pytest.mark.parametrize("side", ["right", "left"])
def test_polar_rank_deficient_partial_isometry_and_positive_factor(side):
    from verin import Integer, PolarDecomposition, sqrt

    a = Matrix([[0, 1], [0, 1], [0, 0]])
    d = a.decomposition("polar", side=side)
    assert isinstance(d, PolarDecomposition)
    u, p = d
    assert (u, p) == (d.U, d.P)
    assert u * u.transpose() * u == u
    assert p == p.transpose()
    if side == "left":
        assert p * u == a
        assert p * p == a * a.transpose()
        assert p[0, 0] == sqrt(2) / Integer(2)
    else:
        assert u * p == a
        assert p * p == a.transpose() * a
        assert p[1, 1] == sqrt(2)


@pytest.mark.parametrize("a_rows", [[[3, 1], [1, 3]], [[1, 3], [3, 1]]])
def test_svd_orders_singular_values_of_a_nondiagonal_gram_matrix(a_rows):
    a = Matrix(a_rows)
    u, s, v = a.decomposition("svd")
    assert s == Matrix([[4, 0], [0, 2]])
    assert u.transpose() * u == v.transpose() * v == Matrix.identity(2)
    assert u * s * v.transpose() == a


@pytest.mark.parametrize("p", [1, 2])
def test_diagonal_norm_remains_valid_when_parameter_order_switches(p):
    x = Symbol("matrix_norm_x")
    norm = Matrix([[x, 0], [0, 3]]).norm(p=p)
    for value, expected in [(0, 3), (-2, 3), (-5, 5)]:
        assert norm.substitute({x: value}).evaluate() == Integer(expected)


@pytest.mark.parametrize("p", [None, 2])
def test_vector_shaped_matrix_norm_uses_complex_magnitudes(p):
    from verin import I

    matrix = Matrix([[3, 4 * I]])
    for value in (matrix, matrix.transpose()):
        assert value.norm(p=p) == Integer(5)


def test_vector_shaped_spectral_norm_allows_symbolic_entries():
    x = Symbol("spectral_row_x")
    norm = Matrix([[3, x]]).norm(p=2)
    for value, expected in [(0, 3), (-4, 5)]:
        assert norm.substitute({x: value}).evaluate() == Integer(expected)


def test_two_axis_spectral_norm_uses_the_hermitian_gram_matrix():
    from verin import I

    a = Matrix([[1, I], [1, -I], [1, I]])
    assert a.norm(p=2) == Integer(2)
    assert a.transpose().norm(p=2) == Integer(2)


def test_two_axis_spectral_norm_with_symbolic_coupling():
    x = Symbol("two_axis_norm_parameter")
    norm = Matrix([[1, 0], [0, 1], [x, x]]).norm(p=2)
    for value, expected in [(0, 1), (2, 3)]:
        assert norm.substitute({x: value}).evaluate() == Integer(expected)


def test_matrix_minimal_polynomial_over_a_finite_field():
    from verin import FiniteField, PolynomialRing

    field = FiniteField(3)
    variable = Symbol("finite_minimal_t")
    _, t = PolynomialRing("finite_minimal_t", coefficient_domain=field)
    a = Matrix([[2, 1, 0], [0, 2, 0], [0, 0, 2]], entry_domain=field)
    # The repeated eigenvalue needs a square factor, not the cube in the
    # characteristic polynomial and not merely its distinct-root factor.
    assert a.minimal_polynomial(variable) == (t - 2)**2


@pytest.mark.parametrize("domain, scale", [("Integers", 1), ("Rationals", 2), ("Reals", 2), ("Complexes", 2)])
def test_declared_characteristic_zero_minimal_polynomial_preserves_its_ring(domain, scale):
    import verin
    from verin import PolynomialRing, Rational

    domain = getattr(verin, domain)
    variable = Symbol("strict_minimal_t")
    ring, t = PolynomialRing("strict_minimal_t", coefficient_domain=domain)
    a = Rational(1, scale)
    matrix = Matrix([[a, 1, 0], [0, a, 0], [0, 0, a]], entry_domain=domain)
    polynomial = matrix.minimal_polynomial(variable)
    assert polynomial.ring == ring
    assert polynomial == (t - a)**2


def test_square_zero_matrix_minimal_polynomial_preserves_degree_change():
    x, t = Symbol("square_zero_parameter"), Symbol("square_zero_variable")
    row = [x, -x, 0]
    result = Matrix([row, row, row]).minimal_polynomial(t)
    assert result.substitute({x: 0}).evaluate() == t
    assert result.substitute({x: 1}).evaluate() == t**2


def test_matrix_minimal_polynomial_uses_the_biggest_jordan_block():
    x = Symbol("matrix_minpoly_x")
    a = Matrix([[2, 1, 0], [0, 2, 0], [0, 0, 2]])
    assert a.minimal_polynomial(x) == (x**2 - 4*x + 4)
    with pytest.raises(ShapeMismatch):
        Matrix([[1, 2]]).minimal_polynomial(x)


@pytest.mark.parametrize("composite", [False, True])
@pytest.mark.parametrize("upper, lower, diagonal, expected", [
    (0, 0, 2, 3),  # Scalar specialization: t - 2 at t=5.
    (1, 0, 2, 9),  # Repeated root but a length-two Jordan chain.
    (0, 1, 2, 9),
    (0, 0, 3, 6),  # Two distinct diagonal entries.
    (1, 2, 2, 7),  # The off-diagonal product contributes to the determinant.
])
def test_symbolic_matrix_minimal_polynomial_preserves_degree_changes(
    composite, upper, lower, diagonal, expected,
):
    t, b, c, d = (Symbol(f"matrix_minpoly_{name}") for name in ("t", "b", "c", "d"))
    # Translate the upper entry without changing any specialization.
    shift = 1 if composite else 0
    polynomial = Matrix([[2, b - shift], [c, d]]).minimal_polynomial(t)
    assert polynomial.substitute({b: upper + shift, c: lower, d: diagonal, t: 5}).evaluate() == Integer(expected)


@pytest.mark.parametrize("kind, options", [
    ("svd", {}), ("svd", {"full": True}),
    ("polar", {"side": "left"}), ("polar", {"side": "right"}),
])
@pytest.mark.parametrize("wide", [False, True])
def test_spectral_factor_solve_preserves_free_variables_and_rejects_inconsistency(kind, options, wide):
    from verin import Undefined

    a = Matrix([[0, 1], [0, 1], [0, 0]])
    if wide:
        a = a.transpose()
    d = a.decomposition(kind, **options)
    b = Matrix([[0], [2]]) if wide else Matrix([[2], [2], [0]])
    solution = d.solve(b)
    assert a * solution == b
    # Check that the free direction is not set to zero. Each shape has
    # an unconstrained first coordinate or difference of coordinates.
    free = solution[0, 0]
    symbols = free.free_symbols()
    assert symbols
    samples = [free.substitute(dict.fromkeys(symbols, k)) for k in (0, 1)]
    assert samples[0] != samples[1]
    inconsistent = Matrix([[1], [2]]) if wide else Matrix([[2], [3], [0]])
    with pytest.raises(Undefined):
        d.solve(inconsistent)


def test_symbolic_diagonalizability_uses_proved_structure():
    from verin import Reals, Unknown

    x = Symbol("spectral_structural_x", domain=Reals)
    assert Matrix([[x, 0], [0, x]]).is_diagonalizable() is True
    assert Matrix([[x, 1], [1, x]]).is_diagonalizable() is True
    assert Matrix([[x, 1], [0, x + 1]]).is_diagonalizable() is True
    assert Matrix([[x, 1], [0, x]]).is_diagonalizable() is False
    assert Matrix([[x, x], [0, x]]).is_diagonalizable() is Unknown


@pytest.mark.parametrize(
    "relation, expected",
    [("projection", True), ("involution", True), ("square_zero", False), ("may_vanish", Unknown)],
)
def test_symbolic_diagonalizability_uses_exact_square_relations(relation, expected):
    x, y = Symbol("square_relation_x"), Symbol("square_relation_y")
    if relation == "square_zero":
        row = [1, x, -1 - x]
    elif relation == "may_vanish":
        row = [x, -x, 0]
    else:
        row = [x, y, 1 - x - y]
    matrix = Matrix([row, row, row])
    if relation == "involution":
        matrix = 2 * matrix - Matrix.identity(3)
    assert matrix.is_diagonalizable() is expected


@pytest.mark.parametrize("offset, expected", [(0, False), (2, True)])
def test_symbolic_diagonalizability_of_independent_blocks(offset, expected):
    x = Symbol("block_diagonalizability_x")
    # The interleaved coordinates form two independent blocks. A shared
    # eigenvalue across blocks does not make either block defective.
    a = Matrix([[x, 0, 1, 0], [0, x + 1, 0, 1], [0, 0, x + offset, 0], [0, 0, 0, x]])
    assert a.is_diagonalizable() is expected


@pytest.mark.parametrize("lower", [False, True])
@pytest.mark.parametrize("corner, expected", [(0, False), (2, True), (None, Unknown)])
def test_symbolic_diagonalizability_when_a_triangular_block_has_a_repeated_root(corner, expected, lower):
    x = Symbol("triangular_diagonalizability_x")
    if corner is None:
        corner = Symbol("triangular_diagonalizability_corner")
    a = Matrix([[x, 1, corner], [0, x + 1, 2], [0, 0, x]])
    if lower:
        a = a.transpose()
    assert a.is_diagonalizable() is expected


@pytest.mark.parametrize("operation", ["cofactor", "rank", "nilpotence", "exponential determinant"])
def test_matrix_operations_keep_domains_of_erased_entries(operation):
    from verin import Condition, Undefined, exp, log

    x = Symbol("matrix_source_domain")
    if operation == "cofactor":
        actual = Matrix([[1, log(x)], [0, 1]]).cofactor(0, 0)
        expected = Integer(1)
    elif operation == "rank":
        actual = Matrix([[1, log(x)]]).rank()
        expected = Integer(1)
    elif operation == "nilpotence":
        actual = Matrix([[0, log(x)], [0, 0]]).is_nilpotent()
        expected = Condition.true
    else:
        actual = exp(Matrix([[1, 1 / x], [0, 2]])).det()
        expected = exp(Integer(3))
    assert actual.substitute({x: 1}).evaluate() == expected.evaluate()
    with pytest.raises(Undefined):
        actual.substitute({x: 0}).evaluate()


@pytest.mark.parametrize("operation", ["row_reduce", "null_space"])
def test_matrix_cases_keep_domains_of_erased_entries(operation):
    from verin import log

    x = Symbol("matrix_case_source_domain")
    result = getattr(Matrix([[1, log(x)], [0, 1]]), operation)()
    case = result.generic
    assert case.condition.substitute({x: 1}).always() is True
    assert case.condition.substitute({x: 0}).always() is False


@pytest.mark.parametrize("operation", ["row_space", "column_space"])
def test_the_dimension_of_a_space_keeps_the_domains_of_the_entries(operation):
    from verin import Undefined, log

    x = Symbol("matrix_space_source_domain")
    dimension = getattr(Matrix([[1, log(x)]]), operation)().generic.dimension
    assert dimension.substitute({x: 1}).evaluate() == Integer(1)
    with pytest.raises(Undefined):
        dimension.substitute({x: 0}).evaluate()


@pytest.mark.parametrize("power", range(1, 7))
@pytest.mark.parametrize("family", ["radical", "trigonometric", "logarithmic"])
def test_hidden_zero_coefficients_match_literal_zero_in_elimination(power, family):
    import random
    import verin as v

    rng = random.Random(5141 + power)
    a, b = rng.randint(2, 8), rng.choice((2, 3, 5, 6, 7, 10, 11))
    trig = rng.choice(("cos(pi/5)-(1+sqrt(5))/4", "sin(pi/5)-cos(3*pi/10)",
                       "tan(pi/6)-sqrt(3)/3"))
    source = {
        "radical": f"sqrt({a*a+b}+{2*a}*sqrt({b}))-({a}+sqrt({b}))",
        "trigonometric": f"{a}*({trig})",
        "logarithmic": f"log({a*b})-log({a})-log({b})",
    }[family]
    zero = v.Expression.parse(source)
    x = v.Symbol("hidden_zero_parameter")
    target = v.Matrix([[0, 3], [0, 6]])
    matrix = v.Matrix([[zero**power, 3], [x * zero**power + zero**max(1, power - 1), 6]])
    right = v.Matrix([[1], [2]])
    assert matrix.pivot_columns() == target.pivot_columns() == [1]
    assert matrix.row_reduce().matrix == target.row_reduce().matrix
    assert matrix.echelon_form() == target.echelon_form()
    assert matrix.rank() == target.rank() == 1
    assert matrix.null_space().basis == target.null_space().basis
    assert matrix.det().evaluate() == target.det().evaluate() == 0
    solution = matrix.linear_solve(right)
    assert solution[1, 0] == v.Rational(1, 3)
    (parameter,) = solution.free_symbols()
    assert solution[0, 0] == parameter
    assert solution.substitute({parameter: 5}) == v.Matrix([[5], [v.Rational(1, 3)]])


@pytest.mark.parametrize("operation", [
    "pivot_columns", "row_reduce", "echelon_form", "rank", "null_space", "det",
])
def test_an_undecided_closed_pivot_is_not_a_parameter_case(operation):
    import verin as v

    # Beyond the bounded exact logarithm proof, and its enclosure meets zero.
    unknown = v.Expression.parse("log(2^4096)-4096*log(2)")
    matrix = v.Matrix([[unknown]])
    with pytest.raises(v.PrecisionNotReached, match="closed constant is zero"):
        result = getattr(matrix, operation)()
        if operation == "det":
            result.evaluate()


@pytest.mark.slow
def test_determinant_budget_limits_nested_polynomial_expansion():
    from datetime import timedelta
    from time import monotonic

    from verin import Expression

    # Each nested product adds one term, but the whole entry takes quadratic
    # work to read. The coefficients stay small throughout the expansion.
    layers = 10_000
    entry = Expression.parse("z*(1+" * layers + "z" + ")" * layers)
    pending = Matrix([[entry]]).det(budget=timedelta(seconds=0.25))
    started = monotonic()
    result = pending.evaluate()
    assert monotonic() - started < 4
    assert [part.reason for part in result.incomplete_parts()] == ["time_limit"]


def test_inversion_and_negative_powers_share_the_closed_zero_test():
    import verin as v

    zero = v.Expression.parse("log(35)-log(5)-log(7)")
    x = v.Symbol("closed_zero_diagonal")
    matrix = v.Matrix([[x * zero**2]])
    assert matrix.is_invertible() is False
    with pytest.raises(v.SingularMatrix):
        matrix.inverse().evaluate()
    with pytest.raises(v.SingularMatrix):
        (matrix**-1).evaluate()
    assert (v.Matrix([[1 + x * zero**2]])**-1).evaluate() == v.Matrix([[1]])
