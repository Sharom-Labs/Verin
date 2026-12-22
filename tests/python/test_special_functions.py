"""The named special namespace and the entire error-function family."""

import builtins

import pytest

import verin
from verin import Expression, I, Symbol, exact, special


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
