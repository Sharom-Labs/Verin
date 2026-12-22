"""Principal branches, fixed-shape derivatives and required keywords."""

import pytest

from verin import Expression, I, Symbol, Undefined, exact, special


@pytest.mark.parametrize("fun", [special.gamma_lower, special.gamma_upper])
def test_shape_must_be_named(fun):
    with pytest.raises(TypeError):
        fun(2)
    with pytest.raises(TypeError):
        fun(2, 1)


# Independently computed with mpmath 1.3.0 at 75 decimal digits.
@pytest.mark.parametrize("fun, argument, shape, value", [
    (special.gamma_lower, 2, exact("0.5"), "1.691806732945198336509541410319840"),
    (special.gamma_upper, 2, exact("0.5"), "0.080647117960317690788626073021306"),
    (special.gamma_lower, exact("0.5"), exact("-1.25"), "3.224282368772412074914854929728487962993335906836689135004"),
    (special.gamma_lower, -1, 3, "-0.718281828459045235360287471352662"),
    (special.gamma_upper, -1, 3, "2.718281828459045235360287471352662"),
])
def test_incomplete_gamma_encloses_real_values(fun, argument, shape, value):
    interval = fun(argument, s=shape).numeric(bits=40).enclosure
    assert exact(value).element_of(interval).always()


@pytest.mark.parametrize("fun, re, im", [
    (special.gamma_lower, "-0.418836346833623263046090644868010", "0.341117001273863323332900183841318"),
    (special.gamma_upper, "1.201380432683303232947926242352898", "-0.410186237864285122631440050051681"),
])
def test_incomplete_gamma_encloses_complex_values(fun, re, im):
    shape = exact("1.25") + I / 2
    argument = -1 + 3 * I / 4
    rect = fun(argument, s=shape).numeric(bits=36).enclosure
    assert exact(re).element_of(rect.real).always()
    assert exact(im).element_of(rect.imaginary).always()


@pytest.mark.parametrize("fun, sign", [(special.gamma_lower, ""), (special.gamma_upper, "-")])
def test_positive_integer_shape_has_no_cut(fun, sign):
    x = Symbol("x")
    assert fun(x, s=2).derivative(x) == Expression.parse(f"{sign}x*exp(-x)")
    with pytest.raises(ValueError, match="fixed shape or order"):
        fun(x, s=x).derivative(x)


def test_lower_incomplete_gamma_shape_pole_is_not_finite():
    with pytest.raises(Undefined):
        special.gamma_lower(1, s=0).numeric(bits=40)


def test_incomplete_gamma_at_zero_uses_the_convergent_endpoint():
    half = exact("0.5")
    lower = special.gamma_lower(0, s=half).numeric(bits=40).enclosure
    upper = special.gamma_upper(0, s=half).numeric(bits=40).enclosure
    assert exact("0").element_of(lower).always()
    assert exact("1.772453850905516027298167483341145182797549456122387128214").element_of(upper).always()


def test_substituting_shape_resolves_the_argument_cut():
    x = Symbol("x")
    shape = Symbol("gamma_shape")
    derivative = special.gamma_upper(x, s=shape).derivative(x)
    assert derivative.substitute({x: -1, shape: 2}) == Expression.parse("exp(1)")
    half = exact("0.5")
    assert derivative.substitute({x: 1, shape: half}) == Expression.parse("-exp(-1)")
    with pytest.raises(Undefined):
        derivative.substitute({x: -1, shape: half})
