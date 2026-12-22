"""The calculus operations from Python: the generated `derivative` and
`jacobian` methods, their options, guards, and errors. The mathematics is
tested in Rust (crates/calculus/tests)."""

import pytest

from verin import Expression, InvalidArgument, Matrix, PositiveReals, Reals, ShapeMismatch, Symbol, Vector

x = Symbol("x")
y = Symbol("y")


def test_derivative_of_a_polynomial():
    assert str((x**3 + 2 * x).derivative(x)) == "3·x² + 2"


def test_order_counts_repeated_derivatives():
    assert str((x**3).derivative(x, 2)) == "6·x"
    assert str((x**3).derivative(x, order=3)) == "6"
    assert (x**3).derivative(x, order=0) == x**3


def test_mixed_partials_chain():
    assert str((x**2 * y**3).derivative(x).derivative(y)) == "6·x·y²"


def test_elementary_functions():
    e = Expression.parse("sin(x)*exp(x)")
    assert str(e.derivative(x)) == "cos(x)·exp(x) + exp(x)·sin(x)"


def test_lost_definedness_becomes_a_guard():
    assert str((x + 1 / y).derivative(x)) == "1  (y ≠ 0)"


def test_a_branch_cut_becomes_a_guard():
    root = Expression.parse("sqrt(x)")
    assert str(root.derivative(x)) == "1/(2·√x)  (¬(x ∈ NonpositiveReals))"
    p = Symbol("p", domain=PositiveReals)
    assert str((p**p).derivative(p)) == "(log(p) + 1)·p^p"


def test_the_variable_must_be_a_symbol():
    with pytest.raises(InvalidArgument):
        (x**2).derivative(2 * x)


@pytest.mark.parametrize("f", [Matrix([[x * y], [x + y**2]]), Vector(x * y, x + y**2)])
def test_jacobian_of_a_vector(f):
    assert f.jacobian([x, y]) == Matrix([[y, x], [1, 2 * y]])


def test_jacobian_in_a_vector_symbol_coordinates():
    q = Symbol("jacobian_q", domain=Reals**2)
    u, v = q[0], q[1]
    f = Vector(u * v, u + v**2, v)
    assert f.jacobian(q) == Matrix([[v, u], [1, 2 * v], [0, 1]])


@pytest.mark.parametrize("f, variables, shape", [(Vector(), [x, y], (0, 2)), (Vector(x), [], (1, 0))])
def test_jacobian_preserves_empty_axes(f, variables, shape):
    from verin import Integer

    assert f.jacobian(variables).shape() == [Integer(n) for n in shape]


def test_jacobian_needs_a_vector():
    with pytest.raises(ShapeMismatch):
        Matrix([[x, y], [y, x]]).jacobian([x])


def test_hessian_exposes_both_triangles_as_matrix_axes():
    from verin import Integer

    result = (x**3 + x * y + 2 * y**2).hessian([x, y])
    assert isinstance(result, Matrix)
    assert result.shape() == [Integer(2), Integer(2)]
    assert result.row(0) == Vector(6 * x, 1)
    assert result.column(0) == Vector(6 * x, 1)
    assert result.row(1) == Vector(1, 4)


def test_hessian_works_with_matrix_operations():
    result = (x**3 + x * y + 2 * y**2).hessian([x, y])
    assert result.det() == 24 * x - 1
    assert result.derivative(x).row(0) == Vector(6, 0)


def test_hessian_representation_round_trips():
    from verin import Integer

    result = (x * y).hessian([x, y])
    assert Expression.parse(str(result)) == result
    assert eval(repr(result), {"Expression": Expression, "Integer": Integer}) == result


def test_hessian_in_vector_coordinates_keeps_input_definedness():
    from verin import Integer

    q = Symbol("hessian_q", domain=Reals**2)
    u, v = q[0], q[1]
    result = (u * v + 1 / u).hessian(q)
    off_diagonal = result.entry(1, 0)
    assert off_diagonal == result.entry(0, 1)
    assert off_diagonal.substitute({q: Vector(2, 0)}) == Integer(1)
    assert off_diagonal != Integer(1)  # The source needed u != 0.
