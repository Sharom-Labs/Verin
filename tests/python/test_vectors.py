"""Standard-frame geometry and definedness across the Python interface."""

import pytest

from verin import Frame, I, Integer, InvalidArgument, Point, ShapeMismatch, Symbol, Vector, infinity


def test_standard_frame_components_survive_substitution():
    x = Symbol("vector_component_x")
    u = Vector(x, 2, 3, frame=Frame.world)
    assert isinstance(Frame.world, Frame)
    assert u.dimension == Integer(3)
    assert u.components(Frame.world) == [x, Integer(2), Integer(3)]
    assert u[0] == x
    assert u[2] == Integer(3)
    with pytest.raises(InvalidArgument):
        u[-1]
    with pytest.raises(InvalidArgument):
        u[3]
    assert u.substitute({x: 7}) == Vector(7, 2, 3)
    assert Point(x, 2, frame=Frame.world).coordinates() == [x, Integer(2)]


@pytest.mark.parametrize("coords", [(1, 2), (-7, 1, 2), (0, 1, 1, 2)])
def test_translating_by_the_displacement_reaches_the_other_point(coords):
    origin = Point(*(0 for _ in coords))
    target = Point(*coords)
    displacement = target - origin
    assert isinstance(displacement, Vector)
    assert origin + displacement == displacement + origin == target
    assert target - displacement == origin
    assert (displacement * 3) / 3 == displacement
    assert -displacement == origin - target


def test_cross_is_oriented_and_orthogonal_to_both_operands():
    a = Vector(1, 0, 0)
    b = Vector(0, 1, 0)
    assert a.cross(b) == Vector(0, 0, 1)
    crossing = Vector(1, 2, 3).cross(Vector(0, 1, 7))
    assert crossing.dot(Vector(1, 2, 3)) == crossing.dot(Vector(0, 1, 7)) == Integer(0)


def test_dot_is_bilinear_but_the_norm_uses_complex_magnitudes():
    u = Vector(3 * I, -4)
    assert u.dot(u) == Integer(7)
    assert u.norm() == u.norm(p=2) == Integer(5)
    assert u.norm(p=1, frame=Frame.world) == Integer(7)
    assert u.norm(p=infinity) == Integer(4)


def test_extracting_a_component_or_a_product_keeps_definedness():
    x = Symbol("vector_guard_x")
    u = Vector(x / x, 0)
    guard = x.not_equal_to(0)
    assert u.components() == [Integer(1).assume(guard), Integer(0).assume(guard)]
    assert u[1] == Integer(0).assume(guard)
    assert u.dot(Vector(0, 1)) == Integer(0).assume(guard)
    assert u.norm() == Integer(1).assume(guard)
    assert Vector(1, 2).norm(p=infinity.assume(guard)) == Integer(2).assume(guard)
    assert Vector(1, 2).components(Frame.world.assume(guard)) == [
        Integer(1).assume(guard), Integer(2).assume(guard)
    ]


def test_invalid_vector_and_point_operations_do_not_fall_back_to_scalar_algebra():
    u, v, p = Vector(1, 2), Vector(1, 2, 3), Point(1, 2)
    for operation in (lambda: u + v, lambda: u.cross(u), lambda: u.dot(v)):
        with pytest.raises(ShapeMismatch):
            operation()
    for operation in (lambda: u * u, lambda: p + p, lambda: p * 2, lambda: u + 1, lambda: abs(u), lambda: u.norm(p=0)):
        with pytest.raises(InvalidArgument):
            operation()


def test_vector_symbol_components_are_derived_and_follow_substitution():
    from verin import Expression, Rational, Reals

    u = Symbol("domain_vector_u", domain=Reals**3)
    assert type(u) is Symbol
    assert u.dimension == Integer(3)
    assert u.components()[1] == u[1]
    assert Expression.parse(str(u[1])) == u[1]
    assert str(u[1]) == "domain_vector_u[1]"
    root = u[1] ** Rational(1, 2)
    assert str(root) == "√domain_vector_u[1]"
    assert Expression.parse(str(root)) == root
    assert u[1].substitute({u: Vector(2, 5, 9)}) == Integer(5)
    assert u.dot(Vector(1, 0, 0)) == u[0]


def test_vector_dimension_remains_symbolic():
    from verin import Naturals, Reals

    n = Symbol("domain_vector_dimension", domain=Naturals)
    u = Symbol("domain_vector_variable_size", domain=Reals**n)
    assert u.dimension == n
    assert u[0] == u[0].assume(Integer(0) < n)


def test_unit_vector_domain_supplies_an_exact_norm_identity():
    from verin import UnitVectors

    n = Symbol("domain_unit_vector_n", domain=UnitVectors(3))
    assert n.dot(n) == n.norm() == Integer(1)


def test_point_symbol_keeps_the_affine_distinction():
    from verin import EuclideanSpace

    p = Symbol("domain_point_p", domain=EuclideanSpace(2))
    assert type(p) is Symbol
    assert (p - p).components() == [Integer(0), Integer(0)]
    assert p.coordinates()[0].substitute({p: Point(7, 8)}) == Integer(7)
    with pytest.raises(InvalidArgument):
        p + p


def test_inner_and_outer_are_distinct_products():
    from verin import Matrix

    a = Vector(I, 2)
    b = Vector(3, 4 * I)
    assert a.inner(b) == 5 * I
    assert a.outer(b) == Matrix([[3 * I, -4], [6, 8 * I]])


def test_distance_midpoint_and_extrapolation_keep_affine_types():
    p, q = Point(1, 2), Point(4, 6)
    assert p.distance(q) == Integer(5)
    assert p.midpoint(q).coordinates() == [Integer(5) / 2, Integer(4)]
    assert p.lerp(q, 2) == Point(7, 10)
    assert Vector.filled(1, 2).lerp(q - p, 2) == Vector(5, 7)


def test_apply_each_can_use_zero_based_indices():
    from verin import Expression

    f = Expression.parse("((#1, #2) ↦ #1 + #2)")
    assert Vector(3, 4, 5).apply_each(f, with_index=True) == Vector(3, 5, 7)
    assert Point(3, 4).apply_each(f, with_index=True) == Point(3, 5)


def test_angle_has_the_requested_orientation_and_vertex():
    from verin import pi

    u, v = Vector(1, 0), Vector(0, -1)
    assert u.angle_to(v) == pi / 2
    assert u.angle_to(v, signed=True) == -pi / 2
    assert Point(2, 1).angle_to(Point(1, 0), at=Point(1, 1), signed=True) == -pi / 2
    assert Vector(1, 0, 0).angle_to(Vector(0, -1, 0), signed=True, axis=Vector(0, 0, 2)) == -pi / 2
    with pytest.raises(InvalidArgument):
        u.angle_to(Vector(0, 0))
    with pytest.raises(InvalidArgument):
        Point(0, 0).angle_to(Point(1, 1))


def test_normalizing_preserves_direction():
    assert Vector(3, 4).normalize() == Vector(Integer(3)/5, Integer(4)/5)
