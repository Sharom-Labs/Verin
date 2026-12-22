"""Coordinate-free identities evaluated with explicit standard-frame axes."""

import pytest

from verin import Covector, Integer, InvalidArgument, Reals, ShapeMismatch, Symbol, Vector


@pytest.mark.parametrize("coefficient", [-3, 0, 7])
def test_cartesian_differential_identities(coefficient):
    x, y, z = axes = tuple(Symbol(name, domain=Reals) for name in ("vc_cart_x", "vc_cart_y", "vc_cart_z"))
    scalar = coefficient * x * y * z + x**2
    gradient = scalar.gradient(axes)
    assert gradient.curl(axes) == Vector(0, 0, 0)
    assert gradient.divergence(axes) == scalar.laplacian(axes)
    assert Vector(scalar, x, y).curl(axes).divergence(axes) == Integer(0)


def test_gradient_is_a_covector_that_pairs_with_a_vector():
    x = Symbol("vc_pair_x", domain=Reals)
    y = Symbol("vc_pair_y", domain=Reals)
    gradient = (x**2 * y).gradient((x, y))
    assert isinstance(gradient, Covector)
    assert gradient.dot(Vector(0, 1)) == x**2


def test_curl_preserves_the_hole_of_a_two_dimensional_gradient():
    x, y = axes = tuple(Symbol(name, domain=Reals) for name in ("vc_hole_x", "vc_hole_y"))
    assert (x / x).gradient(axes).curl(axes) == Integer(0).assume(x.not_equal_to(0))


def test_two_dimensional_curl_is_a_scalar_and_uses_axis_order():
    x, y = axes = tuple(Symbol(name, domain=Reals) for name in ("vc_orientation_x", "vc_orientation_y"))
    field = Vector(-y, x)
    assert field.curl(axes) == Integer(2)
    assert Vector(x, -y).curl((y, x)) == Integer(-2)


def test_vector_laplacian_keeps_components_and_ignores_parameters():
    x, y, p = (Symbol(name, domain=Reals) for name in ("vc_lap_x", "vc_lap_y", "vc_lap_parameter"))
    assert Vector(p * x**2, y**2).laplacian((x, y)) == Vector(2 * p, 2)


def test_cartesian_operators_require_distinct_explicit_axes():
    x = Symbol("vc_explicit_x", domain=Reals)
    with pytest.raises(InvalidArgument, match="Cartesian variables"):
        (x**2).gradient()
    with pytest.raises(InvalidArgument, match="distinct"):
        (x**2).gradient((x, x))
    with pytest.raises(ShapeMismatch):
        Vector(x, 1).curl((x,))
