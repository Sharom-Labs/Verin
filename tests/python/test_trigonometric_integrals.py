"""Sine and cosine integrals on the real axis and in the complex plane."""

import pytest

from verin import Expression, I, Symbol, exact, special

# mpmath 1.3.0 at 75 decimal digits.
@pytest.mark.parametrize("fun, re, im", [
    (special.sine_integral, "1.104222658235581739558753969850168", "0.882453805007917743376124044694948"),
    (special.cosine_integral, "0.882172180555936325050614116656290", "0.287249133519955939527283572386123"),
    (special.hyperbolic_sine_integral, "0.882453805007917743376124044694948", "1.104222658235581739558753969850168"),
    (special.hyperbolic_cosine_integral, "0.882172180555936325050614116656290", "1.283547193274940679704038119253629"),
])
def test_trigonometric_integrals_enclose_both_components(fun, re, im):
    rect = fun(1 + I).numeric(bits=32).enclosure
    assert exact(re).element_of(rect.real).always()
    assert exact(im).element_of(rect.imaginary).always()


@pytest.mark.parametrize("fun", [special.sine_integral, special.hyperbolic_sine_integral])
def test_sine_integral_derivative_is_defined_at_the_removable_origin(fun):
    z = Symbol("z")
    assert fun(0) == Expression.parse("0")
    assert fun(3 * z).derivative(z).substitute({z: 0}) == Expression.parse("3")


@pytest.mark.parametrize("fun, numerator", [
    (special.cosine_integral, "cos"),
    (special.hyperbolic_cosine_integral, "cosh"),
])
def test_cosine_integrals_distinguish_real_paths_from_complex_derivatives(fun, numerator):
    from verin import NonpositiveReals, Reals

    z = Symbol("z")
    assert fun(z).derivative(z) == Expression.parse(f"{numerator}(z)/z").assume(
        ~z.element_of(NonpositiveReals)
    )
    x = Symbol("ci_real", domain=Reals)
    derivative = fun(x).derivative(x)
    on_negative_axis = derivative.substitute({x: -1})
    assert on_negative_axis == Expression.parse(f"-{numerator}(-1)")
    assert derivative.allows(x.equal_to(0)) is False
