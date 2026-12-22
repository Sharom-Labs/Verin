"""Tangential integrals retain orientation, spatial binding and path conditions."""

import pytest

from verin import Coordinates, Curve, Integer, InvalidArgument, Symbol, Vector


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
