"""The real branch, modulus conversion, and unwrapped Jacobi amplitude."""

import pytest

from verin import InvalidArgument, PrecisionNotReached, Rational, Reals, Symbol, exact, log, special


# Decimal references: mpmath 1.4.1 at 75 digits, rounded to 62 significant digits.
@pytest.mark.parametrize("fun,reference", [
    (special.jacobi_sn, "0.47508293602853651008221832470387025874507817180742894802825193"),
    (special.jacobi_cn, "0.87994102296375834213821193993880003559404535353938281062464743"),
    (special.jacobi_dn, "0.97137739883817884282331515747023393330754243358885534118238177"),
])
def test_modulus_sets_the_parameter_to_its_square(fun, reference):
    value = fun(Rational(1, 2), modulus=Rational(1, 2)).numeric(bits=16).enclosure
    assert exact(reference).element_of(value).always()


def test_jacobi_amplitude_is_unwrapped():
    value = special.jacobi_amplitude(5, parameter=Rational(1, 4)).numeric(bits=16).enclosure
    assert exact("4.6628013359701721100904760021751951155698416754196362356128533").element_of(value).always()


def test_unit_parameter_uses_the_finite_hyperbolic_limit():
    value = special.jacobi_sn(log(2), parameter=1).numeric(bits=16).enclosure
    assert Rational(3, 5).element_of(value).always()


def test_jacobi_requires_exactly_one_elliptic_parameter():
    with pytest.raises(InvalidArgument):
        special.jacobi_sn(0)
    with pytest.raises(InvalidArgument):
        special.jacobi_cn(0, parameter=0, modulus=0)


def test_unsupported_branch_does_not_get_a_real_enclosure():
    with pytest.raises(PrecisionNotReached):
        special.jacobi_sn(1, parameter=2).numeric(bits=16)


def test_amplitude_chain_rule_at_origin():
    x = Symbol("jacobi_x", domain=Reals)
    d = special.jacobi_amplitude(2 * x, parameter=Rational(1, 4)).derivative(x)
    value = d.substitute({x: 0}).numeric(bits=16).enclosure
    assert Rational(2, 1).element_of(value).always()


@pytest.mark.parametrize("fn,reference", [
    (special.jacobi_sn, "0.95917711766090922333477044195843103217365628489841556572769659356"),
    (special.jacobi_cn, "-0.24426180810935341245016349839485738296641501107193830519680738442"),
    (special.jacobi_dn, "-0.090317491230807283635399794572372203563128043107457784482351623694"),
])
def test_jacobi_chain_rule_retains_a_varying_parameter(fn, reference):
    x = Symbol("jacobi_both_arguments_x", domain=Reals)
    d = fn(x, parameter=x).derivative(x)
    enclosure = d.substitute({x: Rational(1, 4)}).numeric(bits=16).enclosure
    assert exact(reference).element_of(enclosure).always()


def test_jacobi_amplitude_parameter_derivative_uses_the_unwrapped_phase():
    m = Symbol("jacobi_amp_parameter", domain=Reals)
    d = special.jacobi_amplitude(5, parameter=m).derivative(m)
    enclosure = d.substitute({m: Rational(1, 4)}).numeric(bits=16).enclosure
    reference = exact("-1.3750054959553697214764190911430678142229057891229407221693863784")
    assert reference.element_of(enclosure).always()


def test_jacobi_amplitude_parameter_derivative_at_the_unit_endpoint():
    m = Symbol("jacobi_amp_unit_parameter", domain=Reals)
    d = special.jacobi_amplitude(log(2), parameter=m).derivative(m)
    enclosure = d.substitute({m: 1}).numeric(bits=16).enclosure
    reference = exact("-0.048870563888010938116553575708364686384899973127948949175863998101")
    assert reference.element_of(enclosure).always()


def test_jacobi_dn_parameter_derivative_at_zero_matches_the_radicand_identity():
    from verin import Expression

    m = Symbol("jacobi_dn_zero_parameter", domain=Reals)
    at = Expression.parse("pi/2")
    d = special.jacobi_dn(at, parameter=m).derivative(m)
    enclosure = d.substitute({m: 0}).numeric(bits=16).enclosure
    # At m=0, differentiating dn²=1−m sn² leaves only −sin²(x).
    assert Rational(-1, 2).element_of(enclosure).always()


@pytest.mark.parametrize("fn,power,expected", [
    (special.jacobi_sn, 3, "-5/24"),
    (special.jacobi_cn, 2, "-1/2"),
    (special.jacobi_dn, 2, "-1/8"),
    (special.jacobi_amplitude, 3, "-1/24"),
])
def test_jacobi_functions_have_their_fixed_parameter_origin_jets(fn, power, expected):
    from verin import Expression

    x = Symbol("jacobi_fixed_parameter_origin_x")
    germ = fn(x, parameter=exact("0.25")).series_expansion(x, up_to=3)
    assert germ.coefficient_of(power=x**power) == Expression.parse(expected)


@pytest.mark.parametrize("fun,reference", [
    (special.jacobi_sn, "-0.27011982948618919427889660057694533475192197148339860470206920777"),
    (special.jacobi_cn, "-0.39031900417391107636861148610117982803741673079291529601463025679"),
    (special.jacobi_dn, "-0.066611283262557870067808431642686493945679681256017963503871393641"),
])
def test_jacobi_regular_germ_encloses_its_quadratic_coefficient(fun, reference):
    # Independent mpmath derivatives at 80 digits, divided by 2!.
    x = Symbol("jacobi_regular_jet_x", domain=Reals)
    center = Rational(1, 2)
    germ = fun(2 * x, parameter=Rational(1, 4)).series_expansion(x, at=center / 2, up_to=2)
    coefficient = germ.coefficient_of(power=(x - center / 2)**2) / 4
    assert exact(reference).element_of(coefficient.numeric(bits=14).enclosure).always()


def test_jacobi_amplitude_regular_germ_stays_on_the_unwrapped_branch():
    x = Symbol("jacobi_unwrapped_jet_x", domain=Reals)
    m = Rational(1, 4)
    germ = special.jacobi_amplitude(x, parameter=m).series_expansion(x, at=5, up_to=1)
    slope = germ.coefficient_of(power=x-5)
    # The positive local slope holds without wrapping the center into the
    # principal arcsine interval.
    assert germ.coefficient_of(power=x**0) == special.jacobi_amplitude(5, parameter=m)
    assert exact("0.8663799570174629094795079333638324675322897604069584644945105471").element_of(
        slope.numeric(bits=14).enclosure
    ).always()


def test_jacobi_real_finite_limit_at_fixed_unit_parameter():
    x = Symbol("jacobi_limit_x", domain=Reals)
    assert special.jacobi_dn(x, parameter=1).limit(x, to=2) == special.jacobi_dn(2, parameter=1)


@pytest.mark.parametrize("fn,parameter,sign,expected", [
    (special.jacobi_sn, 1, 1, "1"),
    (special.jacobi_sn, 1, -1, "-1"),
    (special.jacobi_cn, 1, -1, "0"),
    (special.jacobi_dn, 1, 1, "0"),
    (special.jacobi_amplitude, 1, -1, "-pi/2"),
    (special.jacobi_dn, 0, 1, "1"),
    (special.jacobi_amplitude, Rational(1, 4), 1, "∞"),
    (special.jacobi_amplitude, Rational(1, 4), -1, "-∞"),
])
def test_jacobi_unbounded_real_argument_limits(fn, parameter, sign, expected):
    from verin import Expression, infinity

    t = Symbol("jacobi_real_tail_t", domain=Reals)
    assert fn(sign*(t + 1), parameter=parameter).limit(t, to=infinity) == Expression.parse(expected)


@pytest.mark.parametrize("fn,low", [
    (special.jacobi_sn, -1),
    (special.jacobi_cn, -1),
    (special.jacobi_dn, Rational(1, 2)),
])
def test_jacobi_periodic_limit_reports_its_range(fn, low):
    from verin import Integer, NoLimit, infinity

    t = Symbol("jacobi_periodic_tail_t", domain=Reals)
    result = fn(2*t + 1, parameter=Rational(3, 4)).limit(t, to=infinity)
    assert isinstance(result, NoLimit)
    assert result.bounds == [Integer(low) if isinstance(low, int) else low, Integer(1)]


# mpmath at 90 digits on the meromorphic continuations.
@pytest.mark.parametrize("fun,real,imaginary", [
    (special.jacobi_sn, "0.36766959134514421774887084897617517832289507176914172334634589138",
     "0.114777301097814642290519447139753934671650272829775413368085046835"),
    (special.jacobi_cn, "0.938091976315469498853509866332623499439490059825957519664251465225",
     "-0.0449850595205823060410070338938857227843440929644219615190637619505"),
    (special.jacobi_dn, "0.984689299436357384054074744466922830215893030796892837643143836717",
     "-0.0107140707770683884369325717432736686340569093898164211984626313385"),
])
def test_jacobi_meromorphic_functions_enclose_complex_values(fun, real, imaginary):
    from verin import I

    value = fun((3 + I)/8, parameter=Rational(1, 4)).numeric(bits=16).enclosure
    assert exact(real).element_of(value.real).always()
    assert exact(imaginary).element_of(value.imaginary).always()


def test_jacobi_sn_combines_the_imaginary_period_with_nonzero_real_part():
    from verin import I

    m = Rational(1, 4)
    x = Rational(3, 8)
    complementary_quarter_period = special.elliptic_integral_first_kind(parameter=1 - m)
    z = x + I*complementary_quarter_period
    # sn(x+iK'|m) sn(x|m) = 1/sqrt(m) even at cn(K'|1-m)=0.
    # Translate the zero imaginary component before requesting relative
    # precision: the interval approximation of K' cannot prove that zero.
    product = special.jacobi_sn(z, parameter=m) * special.jacobi_sn(x, parameter=m)
    value = (product + I).numeric(bits=12).enclosure
    assert exact("2").element_of(value.real).always()
    assert exact("1").element_of(value.imaginary).always()


@pytest.mark.parametrize("fun,side,residue,linear", [
    (special.jacobi_sn, 1, "2", "5/12"),
    (special.jacobi_cn, 1, "-2*I", "-I/6"),
    (special.jacobi_dn, -1, "I", "-7*I/24"),
])
def test_jacobi_laurent_coefficients_at_imaginary_quarter_period(fun, side, residue, linear):
    from verin import Expression, I

    t = Symbol("jacobi_imaginary_pole_t")
    k_prime = special.elliptic_integral_first_kind(parameter=Rational(3, 4))
    function = fun(t + side*I*k_prime, parameter=Rational(1, 4))
    series = function.series_expansion(t, up_to=1)
    assert series.coefficient_of(power=t**-1) == Expression.parse(residue)
    assert series.coefficient_of(power=t) == Expression.parse(linear)


def test_jacobi_sn_limit_from_right_at_imaginary_quarter_period():
    from verin import I, infinity

    t = Symbol("jacobi_imaginary_pole_limit_t", domain=Reals)
    k_prime = special.elliptic_integral_first_kind(parameter=Rational(3, 4))
    value = special.jacobi_sn(t + I*k_prime, parameter=Rational(1, 4))
    assert value.limit(t, to=0, side="right") == infinity
