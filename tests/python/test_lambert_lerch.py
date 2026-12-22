"""Numerical real Lambert branches and the convergent Lerch branch."""

import pytest

from verin import I, InvalidArgument, PrecisionNotReached, Rational, Reals, Symbol, exact, exp, lambert_w, special


@pytest.mark.parametrize("w,k", [(2, 0), (-2, -1)])
def test_real_lambert_branches_invert_the_forward_map(w, k):
    value = lambert_w(w * exp(w), branch=k).numeric(bits=12).enclosure
    assert Rational(w, 1).element_of(value).always()


@pytest.mark.parametrize("z,k", [(1, 1), (-1, 0)])
def test_lambert_does_not_certify_outside_implemented_branches(z, k):
    with pytest.raises(PrecisionNotReached):
        lambert_w(z, branch=k).numeric(bits=12)


def test_lambert_derivative_includes_the_removable_origin():
    x = Symbol("lambert_x", domain=Reals)
    slope = lambert_w(x).derivative(x).substitute({x: 0}).numeric(bits=12).enclosure
    assert Rational(1, 1).element_of(slope).always()


# The second value is an independent mpmath 1.4.1 reference (75 digits).
@pytest.mark.parametrize("s,a,reference", [
    (0, 3, Rational(8, 7)),
    (2, 1, exact("1.0331188808796272453514824347568755889881754970572626250606065463")),
])
def test_lerch_certifies_values_in_the_open_disk(s, a, reference):
    enclosure = special.lerch_transcendent(Rational(1, 8), s=s, a=a).numeric(bits=12).enclosure
    assert reference.element_of(enclosure).always()


@pytest.mark.parametrize("z,a", [(1, 2), (0, -1)])
def test_lerch_declines_outside_the_open_series_domain(z, a):
    with pytest.raises(PrecisionNotReached):
        special.lerch_transcendent(z, s=2, a=a).numeric(bits=12)


def test_lerch_argument_derivative_at_zero_is_the_linear_coefficient():
    x = Symbol("lerch_x", domain=Reals)
    slope = special.lerch_transcendent(x, s=2, a=2).derivative(x).substitute({x: 0})
    assert Rational(1, 9).element_of(slope.numeric(bits=12).enclosure).always()


def test_lerch_derivative_does_not_drop_a_varying_parameter():
    x = Symbol("lerch_x", domain=Reals)
    with pytest.raises(InvalidArgument):
        special.lerch_transcendent(x, s=x, a=2).derivative(x)


def test_lerch_accepts_complex_shifts_in_the_right_half_plane():
    value = special.lerch_transcendent(0, s=1, a=1+I).numeric(bits=12).enclosure
    assert Rational(1, 2).element_of(value.real).always()
    assert Rational(-1, 2).element_of(value.imaginary).always()
