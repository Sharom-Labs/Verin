"""The named special namespace and the entire error-function family."""

import builtins

import pytest

import verin
from verin import Expression, I, Rational, Symbol, exact, special


def test_special_functions_use_only_the_approved_full_word_names():
    names = {
        "error_function", "complementary_error_function", "imaginary_error_function",
        "exponential_integral", "logarithmic_integral", "generalized_exponential_integral",
        "sine_integral", "cosine_integral",
        "hyperbolic_sine_integral", "hyperbolic_cosine_integral",
        "fresnel_sine", "fresnel_cosine",
        "gamma_function", "log_gamma", "gamma_lower", "gamma_upper", "polygamma",
        "bessel_first_kind", "bessel_second_kind", "modified_bessel_first_kind", "modified_bessel_second_kind",
        "airy_ai", "airy_bi", "hankel_first_kind", "hankel_second_kind",
        "spherical_bessel_first_kind", "spherical_bessel_second_kind",
        "beta_function", "beta_incomplete", "beta_incomplete_regularized",
        "polylog", "zeta_function", "lerch_transcendent",
        "hypergeometric", "appell_f1",
        "chebyshev_first_kind", "chebyshev_second_kind", "hermite_physicists", "hermite_probabilists",
        "legendre", "associated_legendre", "laguerre", "gegenbauer", "jacobi_polynomial",
        "spherical_harmonic", "bernoulli_polynomial",
        "jacobi_sn", "jacobi_cn", "jacobi_dn", "jacobi_amplitude",
        "elliptic_integral_first_kind", "elliptic_integral_second_kind", "elliptic_integral_third_kind",
    }
    assert set(special.__all__) == names
    for name in names:
        assert callable(getattr(special, name))
        assert not hasattr(builtins, name)
        assert not hasattr(verin, name)
    assert not any(hasattr(special, alias) for alias in ("erf", "erfc", "erfi"))


@pytest.mark.parametrize("fun, at_zero, derivative", [
    (special.error_function, 0, "12*z*exp(-9*z^4)/sqrt(pi)"),
    (special.complementary_error_function, 1, "-12*z*exp(-9*z^4)/sqrt(pi)"),
    (special.imaginary_error_function, 0, "12*z*exp(9*z^4)/sqrt(pi)"),
])
def test_error_function_chain_rule_has_no_branch_guard(fun, at_zero, derivative):
    z = Symbol("z")
    assert fun(0) == Expression.parse(str(at_zero))
    result = fun(3*z**2).derivative(z)
    assert result == Expression.parse(derivative)


@pytest.mark.parametrize("function, constant, cubic", [
    (special.error_function, "0", "-2/(3*sqrt(pi))"),
    (special.complementary_error_function, "1", "2/(3*sqrt(pi))"),
    (special.imaginary_error_function, "0", "2/(3*sqrt(pi))"),
])
def test_entire_error_function_series_has_the_normalization_and_cubic(function, constant, cubic):
    z = Symbol("gaussian_entire_series_z")
    germ = function(z).series_expansion(z, up_to=3)
    assert germ.coefficient_of(power=z**0) == Expression.parse(constant)
    assert germ.coefficient_of(power=z**3) == Expression.parse(cubic)


@pytest.mark.parametrize("function, left, right", [
    (special.error_function, "-1", "1"),
    (special.complementary_error_function, "2", "0"),
    (special.imaginary_error_function, "-infinity", "infinity"),
])
def test_error_function_real_limits(function, left, right):
    from verin import infinity

    x = Symbol("gaussian_real_limit_x")
    f = function(x)
    assert f.limit(x, to=-infinity) == Expression.parse(left)
    assert f.limit(x, to=infinity) == Expression.parse(right)


@pytest.mark.parametrize("function, offset", [
    (special.error_function, 0),
    (special.complementary_error_function, 2),
    (special.imaginary_error_function, 0),
])
def test_error_function_reflection_is_exact(function, offset):
    z = Symbol("gaussian_reflection_z")
    assert function(-z) == offset - function(z)


def test_error_and_imaginary_error_functions_exchange_under_rotation():
    z = Symbol("gaussian_rotation_z")
    erf = special.error_function
    erfi = special.imaginary_error_function
    assert erf(I*z) == I*erfi(z)
    assert erfi(I*z) == I*erf(z)


# Decimal references computed independently with mpmath 1.4.1 at 75 digits.
@pytest.mark.parametrize("fun, reference", [
    (special.error_function, "0.84270079294971486934"),
    (special.complementary_error_function, "0.15729920705028513066"),
    (special.imaginary_error_function, "1.6504257587975428760"),
])
def test_error_function_encloses_real_reference(fun, reference):
    interval = fun(1).numeric(bits=40).enclosure
    assert exact(reference).element_of(interval).always()


@pytest.mark.parametrize("fun, re, im", [
    (special.error_function, "1.31615128169794764488027108024367037", "0.19045346923783468628410886196916244"),
    (special.complementary_error_function, "-0.31615128169794764488027108024367037", "-0.19045346923783468628410886196916244"),
    (special.imaginary_error_function, "0.19045346923783468628410886196916244", "1.31615128169794764488027108024367037"),
])
def test_error_function_encloses_both_complex_components(fun, re, im):
    rect = fun(1+I).numeric(bits=32).enclosure
    assert exact(re).element_of(rect.real).always()
    assert exact(im).element_of(rect.imaginary).always()


@pytest.mark.parametrize("x, reference", [
    (10, "2.088487583762544757000786295e-45"),
    (16, "2.328485751571530693364872855e-113"),
])
def test_complementary_error_function_resolves_a_small_positive_tail(x, reference):
    tail = special.complementary_error_function(x).numeric(bits=30).enclosure
    assert exact(reference).element_of(tail).always()
    assert not exact("0").element_of(tail).always()


def dyadic_reference(bits_and_exponent):
    mantissa, exponent = bits_and_exponent
    return Rational(mantissa << max(exponent, 0), 1 << max(-exponent, 0))


# mpmath 1.4.1 at 100 digits, rounded to 130-bit dyadics. Both rays
# are outside the bounded Taylor enclosure route at these arguments.
@pytest.mark.parametrize("z, re, im", [
    (400 + 3*I, (830525301436694462157080626843538809813, -230957),
     (1135649986344871561290707247525744432781, -230960)),
    (3 + 400*I, (840490636469931676123552647238113730628, 230677),
     (-1127254019794555680064787501719521542305, 230679)),
])
def test_complementary_error_function_encloses_large_complex_tails(z, re, im):
    rect = special.complementary_error_function(z).numeric(bits=24).enclosure
    assert dyadic_reference(re).element_of(rect.real).always()
    assert dyadic_reference(im).element_of(rect.imaginary).always()


def test_imaginary_error_function_encloses_a_large_real_value():
    reference = dyadic_reference((1134256390108799248856678785857222780689, 230692))
    assert reference.element_of(special.imaginary_error_function(400).numeric(bits=24).enclosure).always()


# mpmath 1.3.0 at 75 decimal digits, independent of the ball implementation.
@pytest.mark.parametrize("fun, argument, reference", [
    (special.exponential_integral, "1", "1.895117816355936755466520934331634269017060581732707591646"),
    (special.exponential_integral, "-1", "-0.219383934395520273677163775460121649031047293406908207578"),
    (special.logarithmic_integral, "2", "1.045163780117492784844588889194613136522615578151201575833"),
    (special.logarithmic_integral, "0.5", "-0.378671043061087976727207184636560980551234040978213996944"),
])
def test_exponential_and_logarithmic_integral_real_principal_values(fun, argument, reference):
    enclosure = fun(exact(argument)).numeric(bits=40).enclosure
    assert exact(reference).element_of(enclosure).always()


@pytest.mark.parametrize("fun, argument", [
    (special.exponential_integral, 0),
    (special.logarithmic_integral, 1),
])
def test_exponential_and_logarithmic_integral_singularities_are_not_finite(fun, argument):
    from verin import Undefined

    with pytest.raises(Undefined):
        fun(argument).numeric(bits=32)


def test_exponential_integral_derivative_retains_the_complex_branch_guard():
    from verin import NonpositiveReals, Reals

    z = Symbol("z")
    assert special.exponential_integral(z).derivative(z) == Expression.parse("exp(z)/z").assume(
        ~z.element_of(NonpositiveReals)
    )
    x = Symbol("ei_real", domain=Reals)
    derivative = special.exponential_integral(x).derivative(x)
    on_negative_axis = derivative.substitute({x: -1})
    assert on_negative_axis == Expression.parse("-exp(-1)")
    assert derivative.allows(x.equal_to(0)) is False


@pytest.mark.parametrize("fun, re, im", [
    (special.exponential_integral, "1.764625985563854068426738161351238", "2.387769851510522419262792089103796"),
    (special.logarithmic_integral, "0.613911669221195508573360572483673", "2.059584214192577631503059203576739"),
])
def test_exponential_and_logarithmic_integral_complex_principal_branch(fun, re, im):
    rect = fun(1 + I).numeric(bits=36).enclosure
    assert exact(re).element_of(rect.real).always()
    assert exact(im).element_of(rect.imaginary).always()


def test_logarithmic_integral_has_a_continuous_real_endpoint_at_zero():
    assert special.logarithmic_integral(0) == Expression.parse("0")


def test_exponent_one_preserves_a_special_function_with_unknown_scalar_facts():
    value = special.gamma_function(Symbol("gamma_argument"))
    assert value**1 == value


@pytest.mark.parametrize("name,keywords", [
    ("bessel_first_kind", {"order": 2}),
    ("jacobi_polynomial", {"degree": 3, "alpha": 1, "beta": 2}),
    ("generalized_exponential_integral", {"order": 3}),
    ("gamma_function", {}),
])
def test_special_values_round_trip_and_display(name, keywords):
    z = Symbol("z")
    value = getattr(special, name)(z, **keywords)
    assert eval(repr(value), {"special": special, "z": z}) == value
    assert value.to_latex()
    assert value._repr_latex_()
