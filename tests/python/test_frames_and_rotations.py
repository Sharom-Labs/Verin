"""Exact composition and the point/vector distinction under a frame change."""

import pytest

from verin import Frame, Integer, InvalidArgument, Matrix, Point, RigidTransform, Rotation, Vector


@pytest.mark.parametrize("xyz", [(1, 0, -2), (0, 3, 1), (-4, 2, 5)])
def test_rotation_inverse_and_composition(xyz):
    # Independent exact quarter turns about x and z do not commute.
    x_turn = Rotation.quaternion(w=1, x=1, y=0, z=0)
    z_turn = Rotation.matrix(Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]]))
    v = Vector(*xyz)
    x, y, z = xyz
    composed = z_turn * x_turn
    assert composed(v) == Vector(z, x, y)
    assert composed * v == z_turn * (x_turn * v)
    assert composed.inverse() * (composed * v) == v


@pytest.mark.parametrize("xyz", [(1, 0, 0), (0, 0, -3), (9, -1, 2)])
def test_child_pose_maps_points_and_vectors_differently(xyz):
    z_turn = Rotation.quaternion(w=1, x=0, y=0, z=1)
    placement = RigidTransform(rotation=z_turn, translation=Vector(3, 4, 5))
    parent = Frame("test_geometry_parent", pose=placement)
    child = Frame("test_geometry_child", parent=parent, pose=z_turn)
    x, y, z = xyz
    p = Point(*xyz, frame=child)
    v = Vector(*xyz, frame=child)
    assert p == Point(3 - x, 4 - y, 5 + z)
    assert v == Vector(-x, -y, z)
    expected = [Integer(component) for component in xyz]
    assert p.coordinates(child) == expected
    assert v.components(child) == expected
    assert child.pose_in(parent)(Point(*xyz)) == Point(-y, x, z)
    assert child.origin == Point(3, 4, 5)
    assert child.x_axis == Vector(-1, 0, 0)
    assert child.axis(1) == Vector(0, -1, 0)
    assert child.ancestors() == [parent, Frame.world]
    assert Frame.world.parent is None


def test_rotation_rejects_reflection_and_zero_quaternion():
    with pytest.raises(InvalidArgument, match="determinant"):
        Rotation.matrix(Matrix([[1, 0], [0, -1]]))
    with pytest.raises(InvalidArgument, match="nonzero quaternion"):
        Rotation.quaternion(w=0, x=0, y=0, z=0)


def test_rigid_identity_preserves_points():
    point = Point(2, -1, 3)
    assert RigidTransform.identity(3) * point == point


def test_rotation_coordinates_reconstruct_a_half_turn():
    from verin import pi

    r = Rotation.matrix(Matrix([[-1, 0, 0], [0, 1, 0], [0, 0, -1]]))
    w, x, y, z = r.to_quaternion()
    axis, theta = r.to_axis_angle()
    assert theta == r.angle == pi
    assert axis == Vector(0, 1, 0)
    assert Rotation.quaternion(w=w, x=x, y=y, z=z).to_matrix() == r.to_matrix()
    assert Rotation.quaternion(w=-1, x=0, y=0, z=-1).to_quaternion() == Rotation.quaternion(w=1, x=0, y=0, z=1).to_quaternion()


@pytest.mark.parametrize("seq,axes", [("xyz", "fixed"), ("zyx", "moving"), ("xyx", "fixed")])
def test_euler_coordinates_reconstruct_the_rotation(seq, axes):
    from verin import pi

    r = Rotation.euler(seq, (pi / 2, pi / 2, 0), axes=axes)
    angles = r.to_euler(seq, axes=axes)
    assert Rotation.euler(seq, angles, axes=axes).to_matrix() == r.to_matrix()


def test_affine_application_moves_points_and_preserves_normal_pairing():
    from verin import AffineTransform, Symbol, Transform

    t = AffineTransform(linear=Matrix([[2, 1], [0, 3]]), translation=Vector(5, 7))
    assert isinstance(t, Transform)
    assert t.to_homogeneous_matrix() == Matrix([[2, 1, 5], [0, 3, 7], [0, 0, 1]])
    assert t(Point(1, 2)) == Point(9, 13)
    assert t.inverse() * t(Point(1, 2)) == Point(1, 2)
    x, y = Symbol("affine_normal_x"), Symbol("affine_normal_y")
    covector = (2 * x - y).gradient((x, y))
    v = Vector(4, 9)
    assert (t * covector).dot(t * v) == covector.dot(v)


def test_reflection_composition_and_scaling_about_a_point():
    from verin import AffineTransform, Reflection, RigidTransform, Scaling

    x = Reflection(Vector(1, 0, 0))
    y = Reflection(Vector(0, 1, 0))
    turn = x * y
    assert isinstance(turn, Rotation) and isinstance(turn, RigidTransform)
    assert isinstance(turn, AffineTransform)
    assert turn(Vector(3, 5, 7)) == Vector(-3, -5, 7)
    assert Scaling((2, -3), about=Point(1, 1)) * Point(3, 5) == Point(5, -11)
    assert Scaling.along(Vector(1, 0, 0), 2) * Vector(3, 5, 7) == Vector(6, 5, 7)
    assert Scaling(2, about=Point(1, 1)) * Point(3, 5) == Point(5, 9)
    assert isinstance(Scaling((1, 1)), Rotation)
    with pytest.raises(InvalidArgument, match="fixed point"):
        Scaling((1, 1), about=Point(1, 2, 3))
    with pytest.raises(InvalidArgument, match="nonzero scale factors"):
        Scaling(0)


def test_spherical_interpolation_has_no_arbitrary_antipodal_path():
    a, b = Vector(1, 0, 0), Vector(0, 1, 0)
    assert a.slerp(b, 0) == a
    assert a.slerp(b, 1) == b
    with pytest.raises(InvalidArgument, match="opposite"):
        a.slerp(-a, 0)


def test_frame_tree_collects_shared_ancestors_once():
    root = Frame("transform_tree_root")
    a = Frame("transform_tree_a", parent=root)
    b = Frame("transform_tree_b", parent=root)
    world, children = Frame.tree(a, b, root).arguments
    (subtree,) = children.arguments
    parent, branches = subtree.arguments
    assert world == Frame.world
    assert parent == root
    assert [branch.arguments[0] for branch in branches.arguments] == [a, b]
    assert all(not branch.arguments[1].arguments for branch in branches.arguments)


def test_canonical_mirror_pair_reconstructs_the_rotation():
    from verin import Reflection

    r = Rotation.quaternion(w=1, x=0, y=0, z=1)
    v = Vector(1, 2, 3)
    first, second = r.to_reflections(first=Reflection(Vector(1, 0, 0)))
    assert (second * first) * v == r * v
    canonical_first, canonical_second = r.to_reflections()
    assert (canonical_second * canonical_first) * v == r * v
    with pytest.raises(InvalidArgument, match="contains the rotation axis|contain the rotation axis"):
        r.to_reflections(first=Reflection(Vector(0, 0, 1)))


@pytest.mark.parametrize("container", [list, tuple, set])
def test_bulk_application_matches_each_geometric_kind(container):
    from verin import AffineTransform, Symbol

    x, y = Symbol("bulk_normal_x"), Symbol("bulk_normal_y")
    normal = (x + y).gradient((x, y))
    transform = AffineTransform(linear=Matrix([[2, 1], [0, 3]]), translation=Vector(5, 7))
    objects = container([Point(1, 2), Vector(4, 9), normal])
    result = transform * objects
    assert type(result) is container
    assert result == container(transform(item) for item in objects)
    with pytest.raises(TypeError, match="transforms on the left"):
        objects * transform


def test_bulk_application_does_not_guess_points_or_iterate_arbitrary_containers():
    transform = Rotation.identity(3)
    with pytest.raises(InvalidArgument, match=r"Point\(1, 2, 3\)"):
        transform * (1, 2, 3)
    with pytest.raises(TypeError, match="comprehension"):
        transform * iter([Point(1, 2, 3)])


def test_planar_slerp_takes_the_shorter_path():
    from verin import pi

    start = Rotation.identity(2)
    end = Rotation.planar(3 * pi / 2)
    assert start.slerp(end, Integer(1) / 2).to_matrix() == Rotation.planar(-pi / 4).to_matrix()


def test_planar_slerp_rejects_a_tie():
    from verin import pi

    with pytest.raises(InvalidArgument, match="opposite"):
        Rotation.identity(2).slerp(Rotation.planar(pi), Integer(1) / 2)


def test_vectors_cannot_apply_transforms_on_the_right():
    with pytest.raises(TypeError, match="transforms on the left"):
        Vector(1, 2, 3) * Rotation.identity(3)


@pytest.mark.parametrize("step", [0, 1])
def test_pure_translation_keeps_its_displacement(step):
    displacement = Vector(step, 0, 0)
    translation = RigidTransform.translation(displacement)
    assert translation.translation == displacement
    assert translation * Point(2, 3, 4) == Point(2 + step, 3, 4)


def test_frame_tree_rejects_two_placements_with_the_same_name():
    a = Frame("duplicate_tree_frame")
    b = Frame("duplicate_tree_frame", pose=RigidTransform.translation(Vector(1, 0, 0)))
    with pytest.raises(InvalidArgument, match="one frame per name"):
        Frame.tree(a, b)


def test_scaling_per_axis_uses_the_requested_frame_basis():
    from verin import Scaling, pi

    frame = Frame("scaling_basis", pose=Rotation.axis_angle(Vector(0, 0, 1), pi / 2))
    t = Scaling((2, 3, 5), frame=frame)
    assert t * Vector(7, 11, 13) == Vector(21, 22, 65)


def test_symbolic_scaling_does_not_fill_the_zero_factor_hole():
    from verin import Reals, Scaling, Symbol, Undefined

    k = Symbol("scale_symbolic_factor", domain=Reals)
    linear = Scaling((k,)).linear
    assert linear.substitute({k: Integer(-2)}) == Matrix([[-2]])
    with pytest.raises(Undefined):
        linear.substitute({k: Integer(0)})
