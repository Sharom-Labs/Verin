"""Certified beta values and the real incomplete branch."""

import pytest

from verin import InvalidArgument, PrecisionNotReached, Rational, Reals, Symbol, Undefined, special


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


def test_incomplete_beta_does_not_ignore_a_varying_shape():
    x = Symbol("beta_x", domain=Reals)
    with pytest.raises(InvalidArgument):
        special.beta_incomplete(x, alpha=x, beta=2).derivative(x)
