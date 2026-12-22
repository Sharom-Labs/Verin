"""Hypergeometric parameter groups and certified values in the series domains."""

from fractions import Fraction

import pytest

from verin import InvalidArgument, Symbol, exact, special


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
    assert reference.element_of(enclosure).always()


def test_appell_parameter_pair_has_one_entry_per_variable():
    with pytest.raises(InvalidArgument):
        special.appell_f1(0, 0, upper=1, upper_per_variable=(1,), lower=1)


def test_appell_with_equal_upper_and_lower_encloses_separable_value_and_derivative():
    # F₁(1;1,1;1;x,y)=(1-x)⁻¹(1-y)⁻¹ on the bidisk.
    x = Symbol("x")
    y = exact("0.5")
    f = special.appell_f1(x, y, upper=1, upper_per_variable=(1, 1), lower=1)
    point = {x: exact("0.25")}
    for expr, ref in [(f, Fraction(8, 3)), (f.derivative(x), Fraction(32, 9))]:
        assert exact(ref).element_of(expr.substitute(point).numeric(bits=32).enclosure).always()


def test_pfq_and_appell_repr_reconstruct_their_keyword_groups():
    p = special.hypergeometric(1, upper=[], lower=[2])
    f = special.appell_f1(1, 2, upper=3, upper_per_variable=(4, 5), lower=6)
    from verin import Integer

    scope = {"special": special, "Integer": Integer}
    assert eval(repr(p), scope) == p
    assert eval(repr(f), scope) == f


def test_appell_both_argument_derivatives_contribute_to_the_chain_rule():
    # F₁(1;1,1;1;t,2t) = 1/((1-t)(1-2t)); at zero the slope is 3.
    t = Symbol("appell_t")
    f = special.appell_f1(t, 2*t, upper=1, upper_per_variable=(1, 1), lower=1)
    slope = f.derivative(t).substitute({t: 0}).numeric(bits=36).enclosure
    assert exact(3).element_of(slope).always()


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
