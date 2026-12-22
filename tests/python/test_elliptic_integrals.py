"""Elliptic integral parameter convention, branches, and derivative endpoints."""

import pytest

from verin import Expression, InvalidArgument, Symbol, Undefined, exact, special


@pytest.mark.parametrize("fn,reference", [
    (special.elliptic_integral_first_kind, "1.6857503548125960428712036577990769895008009"),
    (special.elliptic_integral_second_kind, "1.4674622093394271554597952669909161360253618"),
])
def test_complete_elliptic_parameter_is_square_of_modulus(fn, reference):
    modulus = exact("0.5")
    expr = fn(parameter=exact("0.25"))
    assert fn(modulus=modulus) == expr
    enclosure = expr.numeric(bits=36).enclosure
    assert exact(reference).element_of(enclosure).always()
    with pytest.raises(InvalidArgument):
        fn(modulus)
    with pytest.raises(InvalidArgument):
        fn(parameter=modulus, modulus=modulus)


def test_complete_elliptic_parameter_one_distinguishes_the_two_kinds():
    with pytest.raises(Undefined):
        special.elliptic_integral_first_kind(parameter=1).numeric(bits=32)
    assert exact("1").element_of(special.elliptic_integral_second_kind(parameter=1).numeric(bits=32).enclosure).always()


@pytest.mark.parametrize("fn", [special.elliptic_integral_first_kind, special.elliptic_integral_second_kind])
def test_incomplete_elliptic_derivative_at_zero_amplitude_is_one(fn):
    phi = Symbol("phi")
    expr = fn(phi, parameter=exact("0.25"))
    slope = expr.derivative(phi).substitute({phi: 0}).numeric(bits=32).enclosure
    assert exact("1").element_of(slope).always()


def test_complete_first_kind_continues_to_real_negative_parameters():
    enclosure = special.elliptic_integral_first_kind(parameter=-1).numeric(bits=36).enclosure
    assert exact("1.311028777146059905232419794945559706841377").element_of(enclosure).always()


@pytest.mark.parametrize("fn,sign", [
    (special.elliptic_integral_first_kind, ""),
    (special.elliptic_integral_second_kind, "-"),
])
def test_complete_parameter_derivative_removes_apparent_pole_at_zero(fn, sign):
    m = Symbol("m")
    slope = fn(parameter=m).derivative(m).substitute({m: 0}).numeric(bits=36).enclosure
    assert exact(sign + "0.3926990816987241548078304229099378605").element_of(slope).always()


def test_third_kind_at_zero_parameter_uses_the_characteristic():
    value = special.elliptic_integral_third_kind(characteristic=exact("0.75"), parameter=0)
    enclosure = value.numeric(bits=36).enclosure
    assert exact("3.141592653589793238462643383279502884").element_of(enclosure).always()
    assert Expression.parse(str(value)) == value
    namespace = {}
    exec(value.to_python(), namespace)
    assert namespace["result"] == value


def test_incomplete_third_kind_preserves_both_denominators_in_the_amplitude_derivative():
    phi = Symbol("phi")
    expr = special.elliptic_integral_third_kind(phi, characteristic=exact("0.5"), modulus=exact("0.5"))
    assert Expression.parse(str(expr)) == expr
    point = Expression.parse("pi/4")
    slope = expr.derivative(phi).substitute({phi: point}).numeric(bits=36).enclosure
    # At pi/4, sin² is 1/2 and the slope is sqrt(8/7) * 4/3.
    assert exact("1.425393290199596718317618564692018781621").element_of(slope).always()


def test_elliptic_text_does_not_guess_a_bare_parameter():
    assert Expression.parse("elliptic_integral_first_kind(modulus=1/2)") == special.elliptic_integral_first_kind(parameter=exact("0.25"))
    with pytest.raises(InvalidArgument, match="supply parameter=m or modulus=k"):
        Expression.parse("elliptic_integral_first_kind(1/2)")
