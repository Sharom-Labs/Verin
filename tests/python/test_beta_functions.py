"""Certified beta values, endpoint germs, and principal branches."""

import pytest

from verin import Integer, PrecisionNotReached, Rational, Reals, Symbol, Undefined, exact, special


@pytest.mark.parametrize("fun,x,a,b,ref", [
    (special.beta_incomplete, Rational(1, 4), 2, 2, Rational(5, 192)),
    (special.beta_incomplete_regularized, Rational(3, 4), 2, 2, Rational(27, 32)),
    (special.beta_incomplete_regularized, 1, 2, 3, Rational(1, 1)),
])
def test_incomplete_beta_encloses_polynomial_integral_and_its_complement(fun, x, a, b, ref):
    assert ref.element_of(fun(x, alpha=a, beta=b).numeric(bits=24).enclosure).always()


def test_complete_beta_encloses_beta_two_three():
    assert Rational(1, 12).element_of(special.beta_function(2, 3).numeric(bits=24).enclosure).always()


def test_incomplete_beta_requires_keyword_shapes():
    with pytest.raises(TypeError):
        special.beta_incomplete(0, 2, 3)
    with pytest.raises(TypeError):
        special.beta_incomplete_regularized(0, alpha=2)


def test_complete_beta_numerator_pole_and_incomplete_cut_do_not_return_finite_values():
    with pytest.raises(Undefined):
        special.beta_function(-1, 3).numeric(bits=24)
    with pytest.raises(PrecisionNotReached):
        special.beta_incomplete(2, alpha=2, beta=Rational(1, 2)).numeric(bits=24)


def test_complete_beta_chain_rule_includes_both_parameters():
    # B(t, 1) = 1/t, and the other parameter contributes the same slope by symmetry.
    t = Symbol("beta_t", domain=Reals)
    p = special.beta_function(t, t).derivative(t).substitute({t: 1})
    assert Rational(-2, 1).element_of(p.numeric(bits=16).enclosure).always()


def test_regularized_beta_derivative_respects_the_real_branch():
    # I_x(2,2) = 3*x² - 2*x³.
    x = Symbol("beta_x", domain=Reals)
    d = special.beta_incomplete_regularized(x, alpha=2, beta=2).derivative(x)
    p = d.substitute({x: Rational(1, 4)})
    assert Rational(9, 8).element_of(p.numeric(bits=24).enclosure).always()
    assert d.allows(x.equal_to(2)) is False


@pytest.mark.parametrize("vary,reference", [
    ("alpha", "-0.149143397569993163677154015182272071009437516795031906765085"),
    ("beta", "0.173286795139986327354308030364544142018875033590063813530170"),
    ("x_and_alpha", "-0.024143397569993163677154015182272071009437516795031906765085"),
])
def test_incomplete_beta_shape_partials_enclose_the_analytic_slope(vary, reference):
    shape = Symbol("beta_varying_shape")
    q = Rational(1, 2)
    if vary == "beta":
        # I_x(1,b) = 1-(1-x)^b.
        value = special.beta_incomplete_regularized(q, alpha=1, beta=shape)
    else:
        # B_x(a,1) = x^a/a, including the path x=a/4.
        x = shape / 4 if vary == "x_and_alpha" else q
        value = special.beta_incomplete(x, alpha=shape, beta=1)
    derivative = value.derivative(shape).substitute({shape: 2})
    assert exact(reference).element_of(derivative.numeric(bits=18).enclosure).always()


def test_incomplete_beta_complex_chart_agrees_with_its_polynomial_case():
    from verin import I

    z = Rational(1, 4) + I/8
    rect = special.beta_incomplete(z, alpha=2, beta=2).numeric(bits=18).enclosure
    # B_z(2,2) has derivative z(1-z) and is zero at zero.
    assert Rational(17, 768).element_of(rect.real).always()
    assert Rational(37, 1536).element_of(rect.imaginary).always()


def test_incomplete_beta_endpoint_jet_keeps_the_noninteger_shape():
    x = Symbol("beta_origin_puiseux_x")
    value = special.beta_incomplete(x, alpha=Rational(1,2), beta=2)
    germ = value.series_expansion(x, up_to=2, side="right")
    assert germ.coefficient_of(power=x**Rational(1,2)) == Integer(2)
    assert germ.coefficient_of(power=x**Rational(3,2)) == Rational(-2,3)


def test_regularized_beta_endpoint_jet_respects_the_reflected_normalization():
    x = Symbol("beta_complement_jet_x")
    value = special.beta_incomplete_regularized(1-x, alpha=2, beta=2)
    germ = value.series_expansion(x, up_to=2, side="right")
    # I_x(2,2)=3x²-2x³; the reflected germ is 1−3x²+O(x³).
    assert germ.without_big_o() == 1-3*x**2


def test_complete_beta_positive_integer_special_value_is_exact():
    assert special.beta_function(3, 4) == Rational(1, 60)


def test_complete_beta_germ_keeps_the_simple_pole_and_finite_part():
    x = Symbol("complete_beta_pole_x")
    jet = special.beta_function(x, Rational(1, 2)).series_expansion(x, up_to=0)
    assert jet.coefficient_of(power=x**-1) == Rational(1, 1)
    finite = jet.coefficient_of(power=x**0).numeric(bits=18).enclosure
    # 2 log(2), an independent reference from the half-shift identity.
    reference = exact("1.386294361119890618834464242916353136151000268720510508241360018987")
    assert reference.element_of(finite).always()


def test_complete_beta_germ_cancels_the_poles_along_the_given_path():
    x = Symbol("complete_beta_crossing_x")
    # The numerator residue in x is -1 and the denominator's is 1/2.
    jet = special.beta_function(x - 1, x + 1).series_expansion(x, up_to=0)
    assert jet.coefficient_of(power=x**0) == Rational(-2, 1)


def test_regularized_beta_uses_principal_branches_in_the_reflected_complex_disk():
    from verin import I

    z = exact("0.8") + I/8
    a = Rational(5, 4) - 3*I/8
    b = Rational(3, 4) + I/8
    rect = special.beta_incomplete_regularized(z, alpha=a, beta=b).numeric(bits=16).enclosure
    # mpmath 1.4.1, 75 decimal places.
    assert exact("0.66430440255524035923156227247605623227488693745273891065269647").element_of(rect.real).always()
    assert exact("0.32054418160346900957874324881972257008505726813561981482968156").element_of(rect.imaginary).always()


def test_incomplete_beta_is_continuous_inside_both_argument_cuts():
    x = Symbol("beta_limit_x", domain=Reals)
    q = Rational(1, 4)
    assert special.beta_incomplete(x, alpha=2, beta=3).limit(x, to=q) == special.beta_incomplete(q, alpha=2, beta=3)


@pytest.mark.parametrize("fun", [special.beta_incomplete, special.beta_incomplete_regularized])
def test_incomplete_beta_keyword_shapes_round_trip(fun):
    from verin import Expression

    x = Symbol("beta_round_trip_x")
    value = fun(x, alpha=Rational(3, 2), beta=Rational(5, 4))
    assert Expression.parse(str(value)) == value
