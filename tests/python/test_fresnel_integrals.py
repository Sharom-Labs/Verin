"""Fresnel integrals with the standard π/2 normalization."""

import pytest

from verin import Expression, I, Symbol, exact, special

# mpmath 1.3.0 at 75 decimal digits.

@pytest.mark.parametrize("fun, chain_point, re, im", [
    (special.fresnel_sine, "1/3", "-2.061888219194840468080716536685709", "2.061888219194840468080716536685709"),
    (special.fresnel_cosine, "2/3", "2.555793778102439024634522388352196", "2.555793778102439024634522388352196"),
])
def test_fresnel_normalization_and_chain_rule(fun, chain_point, re, im):
    z = Symbol("z")
    assert fun(0) == Expression.parse("0")
    derivative = fun(3 * z).derivative(z)
    # sin(π/2) and cos(2π) both equal one; the inner derivative is three.
    assert derivative.substitute({z: Expression.parse(chain_point)}) == Expression.parse("3")
    rect = fun(1 + I).numeric(bits=32).enclosure
    assert exact(re).element_of(rect.real).always()
    assert exact(im).element_of(rect.imaginary).always()


@pytest.mark.parametrize(("fun", "power", "coefficient"), [
    (special.fresnel_sine, 3, "pi/6"),
    (special.fresnel_cosine, 5, "-pi^2/40"),
])
def test_fresnel_origin_jet_integrates_the_quadratic_phase(fun, power, coefficient):
    x = Symbol("fresnel_origin_x")
    germ = fun(x).series_expansion(x, up_to=power)
    assert germ.coefficient_of(power=x**power) == Expression.parse(coefficient)


@pytest.mark.parametrize(("fun", "value"), [
    (special.fresnel_sine, "0.500318174247902099113588996468805432187658420461517512281729437"),
    (special.fresnel_cosine, "0.499992189361937171295518264341438805640254151858648750898077"),
])
def test_real_fresnel_tail_encloses_a_noncentral_phase(fun, value):
    # mpmath 1.4.1 at 80 decimal digits, giving a check independent of the tail expansion.
    assert exact(value).element_of(fun(exact("1000.125")).numeric(bits=28).enclosure).always()


@pytest.mark.parametrize(("fun", "direction"), [(special.fresnel_sine, 1), (special.fresnel_cosine, -1)])
def test_fresnel_integrals_have_signed_half_limits_on_the_real_rays(fun, direction):
    from verin import Rational, Reals, infinity

    x = Symbol("fresnel_ray_x", domain=Reals)
    assert fun(x).limit(x, to=direction*infinity) == Rational(direction, 2)


@pytest.mark.parametrize("fun", [special.fresnel_sine, special.fresnel_cosine])
def test_fresnel_integral_text_round_trips(fun):
    value = fun(Symbol("fresnel_integral_text_x"))
    assert Expression.parse(str(value)) == value
