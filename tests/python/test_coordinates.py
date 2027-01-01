"""Exact vector calculus in orthonormal chart bases."""

import pytest

from verin import Coordinates, Integer, InvalidArgument, Undefined, Unknown, Vector, pi


@pytest.mark.parametrize("coefficient", [-2, 0, 5])
def test_local_laplacian_agrees_in_cartesian_and_polar_charts(coefficient):
    cart = Coordinates.cartesian("chart_metric_x", "chart_metric_y")
    x, y = cart
    polar = Coordinates.polar(radius="chart_metric_r", azimuth="chart_metric_a")
    r, a = polar
    lhs = (coefficient * (x**2 + y**2)).laplacian(cart)
    rhs = (coefficient * r**2).laplacian(polar)
    assert rhs.substitute({r: Integer(2), a: Integer(0)}).simplify() == lhs
    with pytest.raises(Undefined):
        rhs.substitute({r: Integer(0), a: Integer(0)})


@pytest.mark.parametrize("coefficient", [-3, 0, 7])
def test_cylindrical_differential_identities(coefficient):
    chart = Coordinates.cylindrical(radius="chart_identity_r", azimuth="chart_identity_a")
    r, a, z = chart
    scalar = coefficient * r**2 * z
    gradient = scalar.gradient(chart)
    point = {r: Integer(2), a: Integer(0), z: Integer(5)}
    assert gradient.curl().substitute(point).components() == [Integer(0)] * 3
    curl = Vector(chart, (r, coefficient * r * z, z)).curl()
    assert curl.divergence().substitute(point) == Integer(0)


def test_spherical_laplacian_does_not_fill_in_the_axis_or_origin():
    chart = Coordinates.spherical(
        radius="chart_sphere_r", polar="chart_sphere_p", azimuth="chart_sphere_a"
    )
    r, p, a = chart
    answer = (r**2).laplacian()
    assert answer.substitute({r: Integer(2), p: pi / 2, a: Integer(0)}).simplify() == Integer(6)
    for point in (
        {r: Integer(2), p: Integer(0), a: Integer(0)},
        {r: Integer(0), p: pi / 2, a: Integer(0)},
    ):
        with pytest.raises(Undefined):
            answer.substitute(point)


def test_a_chart_owns_its_axes_and_inference_cannot_guess_between_charts():
    x, y = Coordinates.cartesian("chart_owned_x", "chart_owned_y")
    u, v = Coordinates.cartesian("chart_owned_x", "chart_other_y")
    assert x != u
    with pytest.raises(InvalidArgument, match="more than one coordinate system"):
        (x + v).laplacian()
    assert (x**2 + 3 * y**2).laplacian() == Integer(8)


def test_conversion_changes_the_basis_not_just_the_scalar_coordinates():
    polar = Coordinates.polar(radius="chart_conversion_r", azimuth="chart_conversion_a")
    cartesian = Coordinates.cartesian("chart_conversion_x", "chart_conversion_y")
    x, y = cartesian
    radial = Vector(polar, (1, 0)).in_coordinates(cartesian)
    assert radial.substitute({x: Integer(0), y: Integer(2)}).components() == [Integer(0), Integer(1)]


def test_the_hole_of_a_field_moves_to_the_requested_chart():
    x, y = Coordinates.cartesian("chart_hole_x", "chart_hole_y")
    polar = Coordinates.polar(radius="chart_hole_r", azimuth="chart_hole_a")
    r, a = polar
    answer = (x / x * y).laplacian(polar)
    assert set(answer.free_symbols()) <= {r, a}
    assert answer.substitute({r: Integer(2), a: Integer(0)}).simplify() == Integer(0)
    with pytest.raises(Undefined):
        answer.substitute({r: Integer(2), a: pi / 2})


def test_inferred_jacobian_and_hessian_exclude_parameters():
    from verin import Matrix, Symbol

    cart = Coordinates.cartesian("jet_x", "jet_y")
    x, y = cart
    parameter = Symbol("jet_parameter")
    hessian = (x**2 + parameter * x * y).hessian()
    assert hessian.shape() == [Integer(2), Integer(2)]
    assert hessian.row(0) == Vector(2, parameter)
    assert hessian.row(1) == Vector(parameter, 0)
    field = Vector(cart, (parameter * x + y, x**2))
    assert field.jacobian() == Matrix([[parameter, 1], [2 * x, 0]])
    with pytest.raises(InvalidArgument, match="variables"):
        (parameter**2).hessian()


@pytest.mark.parametrize("angular", [False, True])
def test_polar_hessian_contains_change_of_basis_terms(angular):
    chart = Coordinates.polar(radius="hessian_r", azimuth="hessian_phi")
    r, phi = chart
    field = r**2 * phi if angular else r**2
    hessian = field.hessian()
    evaluated = hessian.substitute({r: Integer(1), phi: Integer(0)})
    assert evaluated.shape() == [Integer(2), Integer(2)]
    # The gradient is (2rφ, r) for r²φ and (2r, 0) for r². Its
    # orthonormal-basis derivative includes the change of the basis itself.
    assert evaluated.row(0) == (Vector(0, 1) if angular else Vector(2, 0))
    assert evaluated.column(0) == evaluated.row(0)
    assert evaluated.row(1) == (Vector(1, 0) if angular else Vector(0, 2))
    with pytest.raises(Undefined):
        hessian.substitute({r: Integer(1), phi: pi})


def test_cartesian_field_changes_both_origin_and_basis_between_frames():
    from verin import Frame, RigidTransform, Rotation

    rotation = Rotation.quaternion(w=1, x=0, y=0, z=1)
    pose = RigidTransform(rotation=rotation, translation=Vector(2, 3, 5))
    child = Frame("chart_moving_frame", pose=pose)
    local = Coordinates.cartesian("local_a", "local_b", "local_c", frame=child)
    world = Coordinates.cartesian("world_a", "world_b", "world_c")
    a, _, _ = local
    x, y, z = world
    field = Vector(local, (a, 0, 0)).in_coordinates(world)
    point = {x: Integer(2), y: Integer(7), z: Integer(5)}
    assert field.substitute(point).components() == [Integer(0), Integer(4), Integer(0)]


def test_conservativity_needs_a_potential_not_only_zero_curl():
    chart = Coordinates.cartesian("potential_x", "potential_y")
    x, y = chart
    field = Vector(chart, (2 * x * y, x**2))
    assert field.is_conservative() is True
    assert field.potential().gradient().components() == field.components()
    twisting = Vector(chart, (-y, x))
    assert twisting.is_conservative() is False
    with pytest.raises(InvalidArgument, match="not conservative"):
        twisting.potential()
    vortex = Vector(chart, (-y / (x**2 + y**2), x / (x**2 + y**2)))
    assert vortex.is_conservative() is Unknown


def test_frame_tree_finds_the_frame_in_an_owned_coordinate_expression():
    from verin import Frame

    child = Frame("chart_tree_frame")
    x, _, _ = Coordinates.cartesian("tree_x", "tree_y", "tree_z", frame=child)
    world, descendants = Frame.tree(1 + x).arguments
    (branch,) = descendants.arguments
    assert world == Frame.world
    assert branch.arguments[0] == child


def test_directional_derivative_pairs_in_the_local_basis():
    chart = Coordinates.polar(radius="direction_r", azimuth="direction_phi")
    r, phi = chart
    direction = Vector(chart, (1, 0))
    derivative = (r**2).gradient().dot(direction)
    assert derivative.substitute({r: Integer(2), phi: Integer(0)}) == Integer(4)


def test_polar_basis_is_undefined_even_for_constant_components_at_origin():
    chart = Coordinates.polar(radius="pole_basis_r", azimuth="pole_basis_phi")
    r, phi = chart
    radial = Vector(chart, (1, 0))
    with pytest.raises(Undefined):
        radial.substitute({r: Integer(0), phi: Integer(0)})


def test_polar_vector_laplacian_accounts_for_the_varying_basis():
    chart = Coordinates.polar(radius="vector_laplace_r", azimuth="vector_laplace_phi")
    r, phi = chart
    radial_unit = Vector(chart, (1, 0))
    point = {r: Integer(2), phi: Integer(0)}
    result = radial_unit.laplacian().substitute(point).components()
    assert result == [-Integer(1) / 4, Integer(0)]


@pytest.mark.parametrize("case", ["rational", "rational_log", "exponential", "trigonometric"])
def test_cartesian_potential_recovers_nonpolynomial_gradient(case):
    from verin import cos, exp, sin

    chart = Coordinates.cartesian("potential_general_x", "potential_general_y")
    x, y = chart
    if case == "rational":
        field = Vector(chart, (x**-2, y))
        point = {x: Integer(2), y: Integer(3)}
        expected = [Integer(1) / 4, Integer(3)]
    elif case == "rational_log":
        field = Vector(chart, (1 / x, y))
        point = {x: Integer(-2), y: Integer(3)}
        expected = [-Integer(1) / 2, Integer(3)]
    elif case == "exponential":
        field = Vector(chart, (exp(x + y), exp(x + y)))
        point = {x: Integer(1), y: Integer(-1)}
        expected = [Integer(1), Integer(1)]
    else:
        field = Vector(chart, (cos(x), -sin(y)))
        point = {x: Integer(0), y: Integer(0)}
        expected = [Integer(1), Integer(0)]
    answer = field.potential()
    assert answer.gradient(chart).substitute(point).components() == expected
    if case.startswith("rational"):
        with pytest.raises(Undefined):
            answer.substitute({x: Integer(0), y: Integer(3)})


@pytest.mark.parametrize("kind", ["polar", "cylindrical", "spherical"])
def test_coordinate_potential_recovers_metric_gradient_and_retains_origin(kind):
    from verin import cos, sin

    names = {"radius": f"potential_{kind}_r", "azimuth": f"potential_{kind}_a"}
    if kind == "spherical":
        names["polar"] = "potential_spherical_p"
    chart = getattr(Coordinates, kind)(**names)
    axes = tuple(chart)
    r = axes[0]
    if kind == "polar":
        _, a = axes
        components = (2 * r * a, r)
        inside = (Integer(2), Integer(1))
    elif kind == "cylindrical":
        _, a, z = axes
        components = (2 * r * a * z, r * z, r**2 * a)
        inside = (Integer(2), Integer(1), Integer(3))
    else:
        _, p, a = axes
        components = (sin(p) * cos(a), cos(p) * cos(a), -sin(a))
        inside = (Integer(2), pi / 3, pi / 4)
    field = Vector(chart, components)
    at = dict(zip(axes, inside))
    result = field.potential()
    assert result.gradient(chart).substitute(at).components() == field.substitute(at).components()
    with pytest.raises(Undefined):
        result.substitute({**at, r: Integer(0)})
    with pytest.raises(Undefined):
        result.substitute({**at, a: pi})
    if kind == "spherical":
        with pytest.raises(Undefined):
            result.substitute({**at, p: Integer(0)})


def test_polynomial_potential_verifies_mixed_terms_in_an_exact_sum():
    chart = Coordinates.cartesian("potential_mixed_x", "potential_mixed_y", "potential_mixed_z")
    x, y, z = chart
    field = Vector(chart, (3 * x**2 + y * z, x * z, x * y))
    at = {x: Integer(2), y: Integer(3), z: Integer(5)}
    assert field.potential().gradient(chart).substitute(at).components() == [
        Integer(27), Integer(10), Integer(6),
    ]


def test_potential_of_vortex_restricted_to_half_plane_keeps_its_condition():
    chart = Coordinates.cartesian("potential_half_x", "potential_half_y")
    x, y = chart
    field = Vector(chart, (-y / (x**2 + y**2), x / (x**2 + y**2))).assume(x.greater_than(0))
    potential = field.potential()
    assert potential.gradient(chart).substitute({x: Integer(1), y: Integer(2)}).components() == [
        -Integer(2) / 5, Integer(1) / 5,
    ]
    with pytest.raises(Undefined):
        potential.substitute({x: Integer(-1), y: Integer(2)})
