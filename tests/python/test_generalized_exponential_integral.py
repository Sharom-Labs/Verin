"""Generalized and ordinary exponential integrals use different branches."""

import pytest

from verin import I, NonpositiveReals, Reals, Symbol, exact, special


def test_generalized_exponential_integral_requires_order_as_keyword():
    enclosure = special.generalized_exponential_integral(0, order=2).numeric(bits=40).enclosure
    assert exact("1").element_of(enclosure).always()
    with pytest.raises(TypeError):
        special.generalized_exponential_integral(1)
    with pytest.raises(TypeError):
        special.generalized_exponential_integral(1, 2)


@pytest.mark.parametrize("argument, order, value", [
    (2, exact("0.5"), "0.057026123992892048276458871931179907413505508761721693703"),
    (-1, -2, "-2.718281828459045235360287471352662497757247093699959575"),
])
def test_generalized_exponential_integral_encloses_its_real_value(argument, order, value):
    enclosure = special.generalized_exponential_integral(argument, order=order).numeric(bits=40).enclosure
    assert exact(value).element_of(enclosure).always()


def test_generalized_exponential_integral_differentiates_to_previous_order():
    z = Symbol("z")
    fun = special.generalized_exponential_integral
    assert fun(z, order=2).derivative(z) == -fun(z, order=1)
    # E₀ has no cut away from zero, but E₁ still does.
    expected = -fun(z, order=0)
    assert fun(z, order=1).derivative(z) == expected.assume(~z.element_of(NonpositiveReals))
    with pytest.raises(ValueError, match="fixed shape or order"):
        fun(z, order=z).derivative(z)


def test_generalized_exponential_integral_encloses_both_complex_components():
    # mpmath 1.3.0 at 75 decimal digits.
    z = -1 + 3 * I / 4
    order = exact("1.25") + I / 2
    rect = special.generalized_exponential_integral(z, order=order).numeric(bits=36).enclosure
    assert exact("-1.267904678752873782298732307224190783108256186677619496781").element_of(rect.real).always()
    assert exact("-1.069718081712489437109724238210335283751394494278768722269").element_of(rect.imaginary).always()


@pytest.mark.parametrize(("fun", "origin", "slope"), [
    (special.exponential_integral, 0, exact("1")),
    (special.logarithmic_integral, 1, exact("0.5")),
])
def test_exponential_integral_origin_germs_keep_the_regular_term(fun, origin, slope):
    x = Symbol("exp_integral_jet_x", domain=Reals)
    y = fun(origin + x).series_expansion(x, up_to=1, side="right")
    assert y.coefficient_of(power=x) == slope


def test_logarithmic_integral_tends_to_its_continuous_right_endpoint():
    x = Symbol("li_right_x", domain=Reals)
    assert special.logarithmic_integral(x).limit(x, to=0, side="right") == exact("0")


@pytest.mark.parametrize(("order", "power", "coefficient"), [(2, 2, "-0.5"), (-2, -3, "2")])
def test_generalized_exponential_integral_origin_series_keeps_the_integer_order(order, power, coefficient):
    x = Symbol("generalized_exp_integral_jet_x", domain=Reals)
    y = special.generalized_exponential_integral(x, order=order).series_expansion(x, up_to=2, side="right")
    assert y.coefficient_of(power=x**power) == exact(coefficient)


@pytest.mark.parametrize(("fun", "argument", "mantissa", "exponent"), [
    pytest.param(special.exponential_integral, 4096, 48073877570453744089534491901, 5802, id="ei-growing"),
    pytest.param(special.exponential_integral, -4096, -65286005363531818672536980600, -6017, id="ei-decaying"),
    pytest.param(special.logarithmic_integral, 1 << 4096, 57171182539883091773366291086, 3989, id="li-growing"),
])
def test_exponential_integral_real_tails_enclose_large_and_small_values(fun, argument, mantissa, exponent):
    from verin import Integer

    # mpmath 1.4.1 at 100 decimal digits, rounded to a 96-bit dyadic.
    reference = Integer(mantissa) * Integer(2)**exponent
    assert reference.element_of(fun(argument).numeric(bits=24).enclosure).always()


@pytest.mark.parametrize("fun,keywords", [
    (special.exponential_integral, {}),
    (special.logarithmic_integral, {}),
    (special.generalized_exponential_integral, {"order": exact("0.5")}),
])
def test_exponential_integral_text_preserves_the_head_and_order(fun, keywords):
    from verin import Expression

    value = fun(Symbol("exp_integral_text_x"), **keywords)
    assert Expression.parse(str(value)) == value
