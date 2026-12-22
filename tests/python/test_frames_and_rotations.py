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
