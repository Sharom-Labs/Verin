"""Hypergeometric parameter groups and certified values in the series domains."""

import pytest

from verin import Expression, Integer, InvalidArgument, Rational, Symbol, exact, special


def test_hypergeometric_parameter_lists_are_required_keywords():
    with pytest.raises(TypeError):
        special.hypergeometric(1, [], [])
    with pytest.raises(TypeError):
        special.hypergeometric(1, upper=[])


@pytest.mark.parametrize("z,upper,lower,reference", [
    (1, [], [], exact("2.7182818284590452353602874713526624977572471")),
    (exact("0.5"), [1, 1], [2], exact("1.3862943611198906188344642429163531361510003")),
    (2, [-2, 1], [], exact("5")),
])
def test_hypergeometric_encloses_elementary_and_terminating_reductions(z, upper, lower, reference):
    # The first two series are exp(z) and -log(1-z)/z. The last is 1-2z+2z².
    enclosure = special.hypergeometric(z, upper=upper, lower=lower).numeric(bits=36).enclosure
    enclosed = reference.element_of(enclosure).always()
    assert enclosed


def test_appell_parameter_pair_has_one_entry_per_variable():
    with pytest.raises(InvalidArgument):
        special.appell_f1(0, 0, upper=1, upper_per_variable=(1,), lower=1)


def test_appell_with_equal_upper_and_lower_encloses_separable_value_and_derivative():
    # F₁(1;1,1;1;x,y)=(1-x)⁻¹(1-y)⁻¹ on the bidisk.
    x = Symbol("x")
    y = exact("0.5")
    f = special.appell_f1(x, y, upper=1, upper_per_variable=(1, 1), lower=1)
    point = {x: exact("0.25")}
    for expr, ref in [(f, Rational(8, 3)), (f.derivative(x), Rational(32, 9))]:
        enclosed = ref.element_of(expr.substitute(point).numeric(bits=32).enclosure).always()
        assert enclosed


@pytest.fixture(params=["pfq", "appell"])
def grouped_expression(request):
    if request.param == "pfq":
        return special.hypergeometric(1, upper=[], lower=[2])
    return special.appell_f1(1, 2, upper=3, upper_per_variable=(4, 5), lower=6)


def test_pfq_and_appell_repr_reconstruct_their_keyword_groups(grouped_expression):
    scope = {"special": special, "Integer": Integer}
    reconstructed = eval(repr(grouped_expression), scope) == grouped_expression
    assert reconstructed


def test_hypergeometric_math_text_round_trips_parameter_groups(grouped_expression):
    assert Expression.parse(str(grouped_expression)) == grouped_expression


def test_appell_both_argument_derivatives_contribute_to_the_chain_rule():
    # F₁(1;1,1;1;t,2t) = 1/((1-t)(1-2t)); at zero the slope is 3.
    t = Symbol("appell_t")
    f = special.appell_f1(t, 2*t, upper=1, upper_per_variable=(1, 1), lower=1)
    slope = f.derivative(t).substitute({t: 0}).numeric(bits=36).enclosure
    assert Integer(3).element_of(slope).always()


def test_pfq_shifts_both_lists_when_differentiated():
    t = Symbol("pfq_t")
    # _2F_1(1,1;2;t) = -log(1-t)/t; slope at one half is 4 - 4 log(2).
    f = special.hypergeometric(t, upper=[1, 1], lower=[2])
    slope = f.derivative(t).substitute({t: exact("0.5")}).numeric(bits=36).enclosure
    assert exact("1.227411277760218762331071514167293728").element_of(slope).always()


def test_pfq_lower_parameter_pole_is_distinct_from_safe_termination():
    from verin import Undefined

    with pytest.raises(Undefined):
        special.hypergeometric(exact("0.5"), upper=[1], lower=[-1]).numeric(bits=36)
    polynomial = special.hypergeometric(exact("0.5"), upper=[-1], lower=[-1])
    assert exact("1.5").element_of(polynomial.numeric(bits=36).enclosure).always()


@pytest.mark.parametrize("call", [
    lambda: special.hypergeometric(2, upper=[1, 1], lower=[2]),
    lambda: special.appell_f1(2, 0, upper=1, upper_per_variable=(1, 1), lower=2),
])
def test_no_certified_series_value_is_returned_on_the_principal_cuts(call):
    from verin import PrecisionNotReached

    with pytest.raises(PrecisionNotReached):
        call().numeric(bits=36)


def test_gauss_continues_the_principal_value_to_a_complex_point_outside_the_disk():
    from verin import I

    z = Rational(-5, 4) + I / 8
    a = Rational(7, 8) + I / 4
    value = special.hypergeometric(z, upper=[a, Rational(3, 4)], lower=[Rational(5, 2)])
    ball = value.numeric(bits=24).enclosure
    # mpmath 1.4.1 at 80 decimal digits, evaluated directly at z.
    real_enclosed = exact("0.779932169764365925219782722704318932502854199791069883234976601").element_of(ball.real).always()
    imaginary_enclosed = exact("-0.0356587234669406905399485303387522532370397438060655292559807067").element_of(ball.imaginary).always()
    assert real_enclosed and imaginary_enclosed


@pytest.mark.parametrize(("x", "y", "beta_x", "beta_y", "reference"), [
    (Rational(-3, 2), Rational(-1, 8), Rational(3, 4), Rational(5, 4),
     "0.587631263557029110814438114604710753184412519398390307577493996"),
    (2, Rational(1, 8), -2, Rational(1, 2),
     "0.32917904826694358272328599872181614996731453845668424623475305"),
], ids=["euler-map", "one-terminating-axis"])
def test_appell_continues_off_the_bidisk_without_crossing_a_nonterminating_cut(
    x, y, beta_x, beta_y, reference,
):
    # mpmath 1.4.1 at 80 decimal digits.
    value = special.appell_f1(
        x, y, upper=Rational(3, 2), upper_per_variable=(beta_x, beta_y), lower=Rational(5, 2),
    )
    assert exact(reference).element_of(value.numeric(bits=24).enclosure).always()


@pytest.mark.parametrize("appell", [False, True], ids=["gauss", "appell"])
def test_fixed_parameter_hypergeometric_jets_compose_the_argument_germs(appell):
    x = Symbol("hypergeometric_origin_x")
    if appell:
        # F1(a;1,2;a;x,-x) = (1-x)⁻¹(1+x)⁻².
        expr = special.appell_f1(x, -x, upper=2, upper_per_variable=(1, 2), lower=2)
        coefficient = Integer(2)
    else:
        # 2F1(1,1;2;x) = -log(1-x)/x.
        expr = special.hypergeometric(x, upper=[1, 1], lower=[2])
        coefficient = Rational(1, 3)
    germ = expr.series_expansion(x, up_to=2)
    equal = germ.coefficient_of(power=x**2) == coefficient
    assert equal


def test_appell_with_a_zero_argument_reduces_exactly_to_gauss():
    y = Symbol("appell_zero_axis_y")
    value = special.appell_f1(0, y, upper=2, upper_per_variable=(3, 4), lower=5)
    assert value == special.hypergeometric(y, upper=[2, 4], lower=[5])


def test_gauss_is_continuous_at_an_off_cut_point_outside_the_disk():
    from verin import Reals

    x = Symbol("gauss_regular_limit_x", domain=Reals)
    params = {"upper": [Rational(1, 2), Rational(3, 2)], "lower": [2]}
    point = Rational(-5, 4)
    assert special.hypergeometric(x, **params).limit(x, to=point) == special.hypergeometric(point, **params)
