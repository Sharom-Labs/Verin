"""Generalized and ordinary exponential integrals use different branches."""

import pytest

from verin import I, NonpositiveReals, Symbol, exact, special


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
