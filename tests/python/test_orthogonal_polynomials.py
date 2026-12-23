"""Exact normalizations, not approximate evaluations or analytic continuations."""

import pytest

from verin import Expression, Integer, PrecisionNotReached, Rational, Symbol, exact, special


@pytest.mark.parametrize(("name", "options", "value"), [
    ("chebyshev_first_kind", {"degree": 3}, -1),
    ("chebyshev_second_kind", {"degree": 3}, -1),
    ("hermite_physicists", {"degree": 2}, -1),
    ("hermite_probabilists", {"degree": 2}, Rational(-3, 4)),
    ("legendre", {"degree": 3}, Rational(-7, 16)),
    ("laguerre", {"degree": 2}, Rational(1, 8)),
    ("laguerre", {"degree": 2, "alpha": Rational(1, 2)}, Rational(3, 4)),
    ("gegenbauer", {"degree": 3, "alpha": 2}, -2),
    ("gegenbauer", {"degree": 3, "alpha": 0}, 0),
    ("jacobi_polynomial", {"degree": 1, "alpha": -1, "beta": -1}, 0),
    ("jacobi_polynomial", {"degree": 2, "alpha": 1, "beta": 2}, Rational(-3, 16)),
    ("bernoulli_polynomial", {"degree": 2}, Rational(-1, 12)),
])
def test_half_argument_has_exact_normalization(name, options, value):
    assert getattr(special, name)(Rational(1, 2), **options) == (Integer(value) if isinstance(value, int) else value)


@pytest.mark.parametrize(("function", "expected"), [
    (special.chebyshev_first_kind, -1),
    (special.chebyshev_second_kind, -(10**20 + 2)),
])
def test_chebyshev_endpoints_are_exact_even_for_a_large_integer_degree(function, expected):
    assert function(-1, degree=10**20 + 1) == Integer(expected)


@pytest.mark.parametrize(("phase", "expected"), [(True, -1), (False, 1)])
def test_associated_legendre_phase_is_explicit(phase, expected):
    assert special.associated_legendre(0, degree=1, order=1, condon_shortley_phase=phase) == Integer(expected)


def test_associated_legendre_requires_a_phase_choice():
    with pytest.raises(TypeError):
        special.associated_legendre(0, degree=1, order=1)


def test_polynomial_values_at_endpoints_do_not_form_zero_to_the_zero():
    assert special.associated_legendre(1, degree=2, order=0, condon_shortley_phase=True) == Integer(1)
    assert special.jacobi_polynomial(1, degree=2, alpha=0, beta=0) == Integer(1)


@pytest.mark.parametrize(("degree", "order", "phase", "expected"), [
    (2, -2, True, Rational(1, 8)),
    (1, -1, True, Rational(1, 2)),
    (1, -1, False, Rational(-1, 2)),
])
def test_associated_legendre_negative_order_uses_factorial_ratio(degree, order, phase, expected):
    assert special.associated_legendre(0, degree=degree, order=order, condon_shortley_phase=phase) == expected


# mpmath 1.4.1 at 75 digits: the Condon–Shortley value -sqrt(3/(8*pi)).
@pytest.mark.parametrize(("azimuth", "imaginary"), [("0", False), ("pi/2", True)])
def test_spherical_harmonic_uses_both_angles_and_the_condon_shortley_sign(azimuth, imaginary):
    result = special.spherical_harmonic(
        degree=1, order=1, polar=Expression.parse("pi/2"), azimuth=Expression.parse(azimuth)
    ).numeric(bits=16).enclosure
    reference = exact("-0.34549414947133547926524464603188968313937737032624331348670735489")
    if imaginary:
        assert reference.element_of(result.imaginary).always()
        assert Integer(0).element_of(result.real).always()
    else:
        assert reference.element_of(result).always()


def test_bernoulli_polynomial_differentiates_as_an_exact_polynomial():
    x = Symbol("bernoulli_x")
    derivative = special.bernoulli_polynomial(x, degree=2).derivative(x)
    assert derivative.substitute({x: Rational(2, 3)}) == Rational(1, 3)


@pytest.mark.parametrize("degree", [Symbol("legendre_n"), Rational(1, 2), -1])
def test_unsupported_degrees_remain_named_calls(degree):
    value = special.legendre(0, degree=degree)
    assert value.function == Expression.parse("legendre")
    assert value.arguments == (Integer(0), Integer(degree) if isinstance(degree, int) else degree)


def test_unsupported_associated_legendre_order_does_not_get_an_enclosure():
    value = special.associated_legendre(0, degree=2, order=3, condon_shortley_phase=True)
    with pytest.raises(PrecisionNotReached):
        value.numeric(bits=16)


@pytest.mark.parametrize("x,expected", [(1, 1), (-1, -1), (0, 0)])
def test_legendre_at_exact_special_points_does_not_expand_a_huge_degree(x, expected):
    assert special.legendre(x, degree=(1 << 80) + 1) == Integer(expected)


@pytest.mark.parametrize("order", [-3, 3])
def test_associated_legendre_has_finite_endpoint_for_large_degree(order):
    assert special.associated_legendre(
        1, degree=(1 << 80) + 1, order=order, condon_shortley_phase=True,
    ) == Integer(0)


def test_odd_bernoulli_number_is_zero_at_a_large_degree():
    assert special.bernoulli_polynomial(0, degree=(1 << 80) + 1) == Integer(0)


@pytest.mark.parametrize("degree", [3, 6])
def test_legendre_reflection_has_the_parity_of_the_degree(degree):
    x = Rational(7, 9)
    assert special.legendre(-x, degree=degree) == (-1)**degree * special.legendre(x, degree=degree)


_LARGE_ODD_DEGREE = (1 << 80) + 1


@pytest.mark.parametrize("x,alpha,beta,expected", [
    (1, 0, 2, 1), (-1, 2, 0, -1),
    (1, 1, -3, _LARGE_ODD_DEGREE + 1), (-1, -3, 1, -(_LARGE_ODD_DEGREE + 1)),
    (1, -1, 3, 0),
])
def test_jacobi_endpoints_depend_on_the_corresponding_shape(x, alpha, beta, expected):
    value = special.jacobi_polynomial(x, degree=_LARGE_ODD_DEGREE, alpha=alpha, beta=beta)
    assert value == Integer(expected)


@pytest.mark.parametrize("function,x,alpha,expected", [
    (special.laguerre, 0, 1, _LARGE_ODD_DEGREE + 1),
    (special.laguerre, 0, -1, 0),
    (special.gegenbauer, 1, Rational(1, 2), 1),
    (special.gegenbauer, -1, 1, -(_LARGE_ODD_DEGREE + 1)),
])
def test_orthogonal_point_values_do_not_expand_a_huge_degree(function, x, alpha, expected):
    assert function(x, degree=_LARGE_ODD_DEGREE, alpha=alpha) == Integer(expected)


def test_laguerre_at_zero_keeps_the_signed_binomial_for_negative_integral_shape():
    # L_2^(-5)(x) = x^2/2 + 3x + 6, including the constant term.
    assert special.laguerre(0, degree=2, alpha=-5) == Integer(6)
