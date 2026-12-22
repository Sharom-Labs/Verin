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


@pytest.mark.parametrize(("fun", "coefficient"), [
    (special.sine_integral, "-1/18"),
    (special.hyperbolic_sine_integral, "1/18"),
])
def test_sine_integral_origin_jet_integrates_the_first_nonlinear_term(fun, coefficient):
    x = Symbol("sine_integral_origin_x")
    germ = fun(x).series_expansion(x, up_to=3)
    assert germ.coefficient_of(power=x**3) == Expression.parse(coefficient)


@pytest.mark.parametrize(("fun", "coefficient"), [
    (special.cosine_integral, "-1/4"),
    (special.hyperbolic_cosine_integral, "1/4"),
])
def test_cosine_integral_origin_jet_retains_the_logarithmic_branch(fun, coefficient):
    from verin import Reals

    x = Symbol("cosine_integral_origin_x", domain=Reals)
    right = fun(x).series_expansion(x, up_to=2, side="right")
    assert right.coefficient_of(power=x**2) == Expression.parse(coefficient)
    left = fun(x).series_expansion(x, up_to=2, side="left")
    # The selected left boundary adds iπ to the real logarithmic germ.
    unit = Expression.parse("1")
    left_constant = left.coefficient_of(power=unit).substitute({x: -1})
    right_constant = right.coefficient_of(power=unit).substitute({x: 1})
    assert left_constant == right_constant + Expression.parse("I*pi")


@pytest.mark.parametrize(("fun", "value", "imaginary"), [
    (special.sine_integral, "-1.57034059402395085700680111701232644178467506474100078531154096", False),
    (special.cosine_integral, "0.000889974544519553247067741136812069295950607865139025314104073767", True),
])
def test_real_oscillatory_integral_tail_keeps_the_selected_negative_axis_value(fun, value, imaginary):
    # mpmath 1.4.1 at 80 digits, then Si oddness and Ci's upper boundary.
    ball = fun(exact("-1000.125")).numeric(bits=28).enclosure
    if imaginary:
        assert exact(value).element_of(ball.real).always()
        assert exact("3.14159265358979323846264338327950").element_of(ball.imaginary).always()
    else:
        assert exact(value).element_of(ball).always()


@pytest.mark.parametrize(("fun", "direction", "expected"), [
    (special.sine_integral, 1, "pi/2"),
    (special.cosine_integral, -1, "I*pi"),
])
def test_real_oscillatory_integral_limits_keep_the_branch_constant(fun, direction, expected):
    from verin import Reals, infinity

    x = Symbol("trigonometric_integral_ray_x", domain=Reals)
    assert fun(x).limit(x, to=direction*infinity) == Expression.parse(expected)


@pytest.mark.parametrize(("fun", "mantissa", "imaginary"), [
    (special.hyperbolic_sine_integral, -49490312946846588324831543798, False),
    (special.hyperbolic_cosine_integral, 49490312946846588324831543798, True),
])
def test_hyperbolic_integral_real_tails_keep_the_negative_axis_convention(fun, mantissa, imaginary):
    from verin import Integer

    # mpmath 1.4.1 at 100 decimal digits, rounded to a 96-bit dyadic.
    reference = Integer(mantissa) * Integer(2)**1371
    rect = fun(-1024).numeric(bits=24).enclosure
    if imaginary:
        assert reference.element_of(rect.real).always()
        assert exact("3.14159265358979323846264338327950").element_of(rect.imaginary).always()
    else:
        assert reference.element_of(rect).always()


@pytest.mark.parametrize("fun", [
    special.sine_integral, special.cosine_integral,
    special.hyperbolic_sine_integral, special.hyperbolic_cosine_integral,
])
def test_trigonometric_integral_text_round_trips(fun):
    value = fun(Symbol("trigonometric_integral_text_x"))
    assert Expression.parse(str(value)) == value
