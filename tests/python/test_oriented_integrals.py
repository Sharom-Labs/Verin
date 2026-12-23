"""Tangential integrals retain orientation, spatial binding and path conditions."""

import pytest

from verin import Coordinates, Curve, Integer, InvalidArgument, Reals, Symbol, Vector, sqrt


@pytest.mark.parametrize(("reverse", "expected"), [(False, 18), (True, -18)])
def test_line_integral_uses_the_curve_velocity_and_orientation(reverse, expected):
    chart = Coordinates.cartesian("line_x", "line_y")
    _, y = chart
    t = Symbol("line_t")
    field = Vector(chart, (y, 0))
    path = Curve.parametric(t, (t**2, t), over=(0, 3))
    if reverse:
        path = path.reversed()
    assert field.line_integral(along=path) == Integer(expected)


def test_curve_parameter_does_not_capture_a_free_field_parameter():
    chart = Coordinates.cartesian("capture_x", "capture_y")
    x, _ = chart
    t = Symbol("capture_t")
    field = Vector(chart, (t * x, 0))
    path = Curve.parametric(t, (t, 0), over=(0, 2))
    assert field.line_integral(along=path).substitute({t: Integer(3)}) == Integer(6)


@pytest.mark.parametrize(("start", "complete"), [(1, True), (-1, False)])
def test_zero_tangential_component_does_not_fill_a_hole_in_the_field(start, complete):
    chart = Coordinates.cartesian("hole_x", "hole_y")
    x, _ = chart
    t = Symbol("hole_t")
    field = Vector(chart, (0, x / x))
    path = Curve.parametric(t, (t, 0), over=(start, 2))
    result = field.line_integral(along=path)
    assert result.is_complete() is complete
    if complete:
        assert result == Integer(0)


def test_line_integral_requires_an_explicit_ambient_chart_for_a_symbolic_vector():
    t = Symbol("ambiguous_t")
    path = Curve.parametric(t, (t, 0), over=(0, 1))
    with pytest.raises(InvalidArgument, match="explicit Cartesian chart"):
        Vector(t, 0).line_integral(along=path)


def test_stationary_component_does_not_fill_a_hole_in_the_curve():
    t = Symbol("curve_hole_t")
    path = Curve.parametric(t, (t / t, t), over=(-1, 1))
    assert not Vector(1, 0).line_integral(along=path).is_complete()


@pytest.mark.parametrize("reverse", [False, True])
def test_scalar_curve_integral_uses_unsigned_arc_length(reverse):
    x, y = Coordinates.cartesian("arc_x", "arc_y")
    t = Symbol("arc_t")
    path = Curve.parametric(t, (3 * t, 4 * t), over=(0, 1))
    if reverse:
        path = path.reversed()
    result = (x + y).integrate((x, y), over=path).evaluate()
    assert result == Integer(35) / 2


def test_scalar_curve_integral_binds_ambient_axes_without_capturing_parameters():
    x, y = Coordinates.cartesian("arc_capture_x", "arc_capture_y")
    t = Symbol("arc_capture_t", domain=Reals)
    path = Curve.parametric(t, (t, t), over=(0, 1))
    result = (x - y + t).integrate((x, y), over=path).evaluate()
    result = result.substitute({t: Integer(3)})
    assert result == 3 * sqrt(2)


def test_stationary_curve_does_not_fill_a_hole_in_the_scalar_integrand():
    x, y = Coordinates.cartesian("arc_hole_x", "arc_hole_y")
    t = Symbol("arc_hole_t")
    path = Curve.parametric(t, (t**3, 0), over=(-1, 1))
    result = (x / x).integrate((x, y), over=path).evaluate()
    assert not result.is_complete()


def test_scalar_curve_quadrature_uses_the_same_arc_length_measure():
    x, y = Coordinates.cartesian("arc_numeric_x", "arc_numeric_y")
    t = Symbol("arc_numeric_t")
    path = Curve.parametric(t, (3 * t, 4 * t), over=(0, 1))
    integral = (x + y).integrate((x, y), over=path)
    assert integral.is_deferred
    enclosure = integral.numeric(bits=20).enclosure
    assert (Integer(35) / 2).element_of(enclosure).always() is True
