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
    endpoint = special.elliptic_integral_second_kind(parameter=1)
    assert endpoint == exact("1")
    assert exact("1").element_of(endpoint.numeric(bits=32).enclosure).always()


@pytest.mark.parametrize("fn", [special.elliptic_integral_first_kind, special.elliptic_integral_second_kind])
def test_zero_parameter_is_exact_at_complete_and_noncentral_real_amplitudes(fn):
    from verin import pi

    assert fn(parameter=0) == pi / 2
    assert fn(4, parameter=0) == exact("4")


def test_elliptic_third_kind_at_zero_characteristic_reduces_to_first_kind():
    m = exact("0.25")
    assert special.elliptic_integral_third_kind(characteristic=0, parameter=m) == special.elliptic_integral_first_kind(parameter=m)


@pytest.mark.parametrize("fn", [special.elliptic_integral_first_kind, special.elliptic_integral_second_kind])
def test_incomplete_elliptic_derivative_at_zero_amplitude_is_one(fn):
    phi = Symbol("phi")
    expr = fn(phi, parameter=exact("0.25"))
    slope = expr.derivative(phi).substitute({phi: 0}).numeric(bits=32).enclosure
    assert exact("1").element_of(slope).always()


@pytest.mark.parametrize("fn,real,imaginary", [
    (special.elliptic_integral_first_kind,
     "1.33623743099393810128584716371340844843165874303640282084231998",
     "1.08023691166775407906610903918885370221612848375025868882177934"),
    (special.elliptic_integral_second_kind,
     "0.81578769155080135919667924847531023756661283414865101739046842",
     "-0.70302019310627958547097644160571323751894375363806104224196289"),
])
def test_complete_elliptic_encloses_the_principal_complex_branch_outside_the_disk(fn, real, imaginary):
    from verin import I

    # mpmath at 90 decimal digits; m=2+i/2 lies outside the moment disk.
    value = fn(parameter=2 + I / 2).numeric(bits=24).enclosure
    assert exact(real).element_of(value.real).always()
    assert exact(imaginary).element_of(value.imaginary).always()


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


def test_complete_third_kind_uses_the_principal_complex_root_at_zero_parameter():
    from verin import I

    # 1 − n = (2 + i)^2, so the principal formula gives π(2 − i)/10.
    value = special.elliptic_integral_third_kind(characteristic=-2-4*I, parameter=0)
    rect = value.numeric(bits=24).enclosure
    assert exact("0.62831853071795864769252867665590").element_of(rect.real).always()
    assert exact("-0.31415926535897932384626433832795").element_of(rect.imaginary).always()


def test_incomplete_third_kind_preserves_both_denominators_in_the_amplitude_derivative():
    phi = Symbol("phi")
    expr = special.elliptic_integral_third_kind(phi, characteristic=exact("0.5"), modulus=exact("0.5"))
    assert Expression.parse(str(expr)) == expr
    point = Expression.parse("pi/4")
    slope = expr.derivative(phi).substitute({phi: point}).numeric(bits=36).enclosure
    # At pi/4, sin² is 1/2 and the slope is sqrt(8/7) * 4/3.
    assert exact("1.425393290199596718317618564692018781621").element_of(slope).always()


@pytest.mark.parametrize("parameter_varies", [False, True])
def test_complete_third_kind_partials_are_regular_on_the_parameter_diagonal(parameter_varies):
    x = Symbol("elliptic_third_diagonal_x")
    fixed = exact("0.125")
    n, m = (fixed, x) if parameter_varies else (x, fixed)
    f = special.elliptic_integral_third_kind(characteristic=n, parameter=m)
    slope = f.derivative(x).substitute({x: fixed}).numeric(bits=18).enclosure
    # mpmath (90 digits) for the characteristic partial. On n=m the
    # parameter's differentiated integrand is exactly half as large.
    reference = exact("1.0095368368383493131906144521511249114822559707724388428908698155")
    if parameter_varies:
        reference /= 2
    assert reference.element_of(slope).always()


# mpmath (90 digits), differentiating the full complex-valued call.
_THIRD_COUPLED_REFERENCE = (
    exact("0.513042148973958805154166226392000394029953053581572081606936"),
    exact("0.020277606744489895454671142563565776939822133496392208001874"),
)


def test_incomplete_third_kind_retains_all_three_chain_rule_terms():
    from verin import I

    x = Symbol("elliptic_third_coupled_x")
    phi = exact("0.25") + I / 8 + x / 2
    f = special.elliptic_integral_third_kind(phi, characteristic=x, parameter=x / 2)
    slope = f.derivative(x).substitute({x: exact("0.125")}).numeric(bits=18).enclosure
    real, imaginary = _THIRD_COUPLED_REFERENCE
    assert real.element_of(slope.real).always()
    assert imaginary.element_of(slope.imaginary).always()


def test_elliptic_text_does_not_guess_a_bare_parameter():
    assert Expression.parse("elliptic_integral_first_kind(modulus=1/2)") == special.elliptic_integral_first_kind(parameter=exact("0.25"))
    with pytest.raises(InvalidArgument, match="supply parameter=m or modulus=k"):
        Expression.parse("elliptic_integral_first_kind(1/2)")



@pytest.mark.parametrize("fn,expected", [
    (special.elliptic_integral_first_kind, "4.85297119557090500888141288976722138563195578168279445273425583974361727466"),
    (special.elliptic_integral_second_kind, "1.00212568907169025787732745194166508791628859358365740893204423908956903088"),
])
def test_complete_elliptic_encloses_values_near_parameter_one(fn, expected):
    # Independent mpmath 90-digit references; direct binomial tails are slow here.
    ball = fn(parameter=exact("0.9990234375")).numeric(bits=28).enclosure
    assert exact(expected).element_of(ball).always()


@pytest.mark.parametrize("fn,amplitude,parameter,expected", [
    (special.elliptic_integral_first_kind, "-3.25", "0.25", "-3.47996108547193975930178556126545221515169851412967681244576681140454954957"),
    (special.elliptic_integral_second_kind, "-3.25", "0.25", "-3.04327878227788087495332006010931861064877089212982596348564058426651362127"),
    (special.elliptic_integral_first_kind, "-0.5", "-0.75", "-0.4861997240170594144490964209508348542752825521598160534435756968"),
    (special.elliptic_integral_second_kind, "-0.5", "-0.75", "-0.5144943769945738781077299770238438310018110011476043454945161901"),
])
def test_incomplete_elliptic_integrals_keep_the_oriented_real_amplitude(fn, amplitude, parameter, expected):
    # Stored mpmath references include a central negative-parameter chart.
    ball = fn(exact(amplitude), parameter=exact(parameter)).numeric(bits=28).enclosure
    assert exact(expected).element_of(ball).always()


@pytest.mark.parametrize("complex_parameter", [False, True], ids=["real", "complex"])
def test_complete_elliptic_enclosures_satisfy_legendre_relation(complex_parameter):
    from verin import I

    k, e = special.elliptic_integral_first_kind, special.elliptic_integral_second_kind
    m = (1 + I) / 4 if complex_parameter else exact("0.25")
    complementary = 1 - m
    k_m, k_c = k(parameter=m), k(parameter=complementary)
    e_m, e_c = e(parameter=m), e(parameter=complementary)
    relation = k_m * e_c + e_m * k_c - k_m * k_c
    half_pi = exact("1.57079632679489661923132169163975")
    if complex_parameter:
        # Give the zero imaginary residual a nonzero scale for refinement.
        enclosure = (relation + I).numeric(bits=24).enclosure
        enclosed_real = half_pi.element_of(enclosure.real).always()
        enclosed_imaginary = exact("1").element_of(enclosure.imaginary).always()
        assert enclosed_real and enclosed_imaginary
    else:
        assert half_pi.element_of(relation.numeric(bits=24).enclosure).always()


def test_third_kind_real_amplitude_continues_across_its_first_quadrant():
    value = special.elliptic_integral_third_kind(exact("1.75"), parameter=exact("0.25"), characteristic=exact("0.125"))
    reference = exact("2.04218431135476913500877906175088297480832281402087591792002008077396304911")
    assert reference.element_of(value.numeric(bits=24).enclosure).always()


@pytest.mark.parametrize("fn,expected", [
    (special.elliptic_integral_first_kind, "9*pi/128"),
    (special.elliptic_integral_second_kind, "-3*pi/128"),
])
def test_complete_elliptic_integrals_have_their_parameter_origin_jets(fn, expected):
    x = Symbol("elliptic_parameter_origin_x")
    germ = fn(parameter=x).series_expansion(x, up_to=2)
    assert germ.coefficient_of(power=x**2) == Expression.parse(expected)


@pytest.mark.parametrize("fn,expected", [
    (special.elliptic_integral_first_kind, "1/24"),
    (special.elliptic_integral_second_kind, "-1/24"),
])
def test_incomplete_elliptic_integrals_have_their_amplitude_origin_jets(fn, expected):
    x = Symbol("elliptic_amplitude_origin_x")
    germ = fn(x, parameter=exact("0.25")).series_expansion(x, up_to=3)
    assert germ.coefficient_of(power=x**3) == Expression.parse(expected)


def test_complete_elliptic_first_kind_has_a_logarithmic_germ_at_parameter_one():
    m = Symbol("elliptic_first_kind_endpoint_m")
    germ = special.elliptic_integral_first_kind(parameter=m).series_expansion(m, at=1, up_to=0, side="left")
    # The order-zero jet at m=1/2 is log(4) + log(2)/2.
    value = germ.without_big_o().substitute({m: exact("0.5")})
    assert exact("1.73286795139986327354308030364544").element_of(value.numeric(bits=22).enclosure).always()


def test_complete_elliptic_second_kind_has_finite_constant_at_parameter_one():
    m = Symbol("elliptic_second_kind_endpoint_m")
    germ = special.elliptic_integral_second_kind(parameter=m).series_expansion(m, at=1, up_to=0, side="left")
    assert germ.without_big_o() == exact("1")


def test_a_noncentral_zero_of_sine_is_not_a_zero_amplitude_jet():
    from verin import pi

    x = Symbol("elliptic_noncentral_amplitude_x")
    value = special.elliptic_integral_first_kind(pi + x, parameter=exact("0.25"))
    try:
        germ = value.series_expansion(x, up_to=1)
    except InvalidArgument:
        return
    # F(π | 1/4) = 2K(1/4), not zero. Accept a certified jet if available.
    constant = germ.coefficient_of(power=x**0)
    reference = exact("3.37150070962519208574240731559815")
    assert reference.element_of(constant.numeric(bits=22).enclosure).always()


@pytest.mark.parametrize("fn,parameter,reference", [
    (special.elliptic_integral_first_kind, 0, "0.0198161268990129366684372097962126250471796174"),
    (special.elliptic_integral_second_kind, 0, "-0.0198161268990129366684372097962126250471796174"),
    (special.elliptic_integral_first_kind, 1, "0.0250675665952100329802476814379378247838914273"),
    (special.elliptic_integral_first_kind, exact("0.5"), "0.0221370965997646217394730544273410949283351454"),
], ids=["first-at-zero", "second-at-zero", "first-at-one", "first-interior"])
def test_incomplete_parameter_derivative_agrees_with_the_regular_continuation(fn, parameter, reference):
    # mpmath at 90 decimal digits, differentiating in m with amplitude 1/2.
    m = Symbol("incomplete_elliptic_m")
    value = fn(exact("0.5"), parameter=m).derivative(m).substitute({m: parameter})
    enclosed = exact(reference).element_of(value.numeric(bits=22).enclosure).always()
    assert enclosed


def test_incomplete_second_kind_differentiates_both_amplitude_and_parameter():
    # mpmath at 90 decimal digits, differentiating t -> E(t | t) at t=1/2.
    t = Symbol("incomplete_elliptic_t")
    value = special.elliptic_integral_second_kind(t, parameter=t).derivative(t)
    point = value.substitute({t: exact("0.5")}).numeric(bits=22).enclosure
    enclosed = exact("0.9202283778573517507291061158936303521268925059").element_of(point).always()
    assert enclosed
