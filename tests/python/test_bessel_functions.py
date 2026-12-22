"""Principal cylindrical and spherical Bessel functions, including their cuts."""

import pytest

from verin import InvalidArgument, PrecisionNotReached, Rational, Reals, Symbol, Undefined, exact, special


# Decimal references: mpmath 1.4.1 at 75 digits, rounded to 62 significant digits.

@pytest.mark.parametrize("fun,ref", [
    (special.bessel_first_kind, "0.76519768655796655144971752610266322090927428975532524186154755"),
    (special.bessel_second_kind, "0.088256964215676957982926766023515162827817523090675546711043848"),
    (special.modified_bessel_first_kind, "1.2660658777520083355982446252147175376076703113549622068081353"),
    (special.modified_bessel_second_kind, "0.42102443824070833333562737921260903613621974822666047229896955"),
    (special.spherical_bessel_first_kind, "0.84147098480789650665250232163029899962256306079837106567275171"),
    (special.spherical_bessel_second_kind, "-0.54030230586813971740093660744297660373231042061792222767009726"),
])
def test_order_zero_encloses_reference_on_positive_axis(fun, ref):
    assert exact(ref).element_of(fun(1, order=0).numeric(bits=16).enclosure).always()


@pytest.mark.parametrize("fun,imaginary", [
    (special.hankel_first_kind, "0.088256964215676957982926766023515162827817523090675546711043848"),
    (special.hankel_second_kind, "-0.088256964215676957982926766023515162827817523090675546711043848"),
])
def test_hankel_kinds_have_opposite_imaginary_parts(fun, imaginary):
    rect = fun(1, order=0).numeric(bits=16).enclosure
    assert exact("0.76519768655796655144971752610266322090927428975532524186154755").element_of(rect.real).always()
    assert exact(imaginary).element_of(rect.imaginary).always()


def test_cylindrical_negative_integer_is_not_a_parameter_pole():
    value = special.bessel_first_kind(-1, order=-1).numeric(bits=16).enclosure
    assert exact("0.44005058574493351595968220371891491312737230199276525113675817").element_of(value).always()


def test_noninteger_cylindrical_does_not_certify_a_value_on_the_cut():
    with pytest.raises(PrecisionNotReached):
        special.bessel_first_kind(-1, order=Rational(1, 2)).numeric(bits=16)


def test_second_kind_origin_is_not_finite():
    with pytest.raises(Undefined):
        special.modified_bessel_second_kind(0, order=0).numeric(bits=16)


def test_cylindrical_derivative_chain_rule_at_origin():
    x = Symbol("bessel_x", domain=Reals)
    d = special.bessel_first_kind(2 * x, order=1).derivative(x)
    value = d.substitute({x: 0}).numeric(bits=16).enclosure
    assert Rational(1, 1).element_of(value).always()


def test_bessel_order_is_required_and_not_silently_dropped_by_derivative():
    with pytest.raises(TypeError):
        special.bessel_first_kind(1, 0)
    x = Symbol("bessel_x", domain=Reals)
    with pytest.raises(InvalidArgument):
        special.bessel_second_kind(x, order=x).derivative(x)
