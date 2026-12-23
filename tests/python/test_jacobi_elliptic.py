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


def test_jacobi_does_not_drop_a_varying_parameter():
    x = Symbol("jacobi_x", domain=Reals)
    with pytest.raises(InvalidArgument):
        special.jacobi_dn(x, parameter=x).derivative(x)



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
