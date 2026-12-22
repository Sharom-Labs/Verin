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
