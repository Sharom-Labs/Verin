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
