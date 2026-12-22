"""The initial values of the two entire Airy solutions."""

import pytest

from verin import Reals, Symbol, exact, special


# Decimal references: mpmath 1.4.1 at 75 digits, rounded to 62 significant digits.

@pytest.mark.parametrize("fun,ref", [
    (special.airy_ai, "0.35502805388781723926006318600418317639797917419917724058332651"),
    (special.airy_bi, "0.61492662744600073515092236909361355359472818864859650504087875"),
])
def test_airy_initial_value(fun, ref):
    assert exact(ref).element_of(fun(0).numeric(bits=16).enclosure).always()


@pytest.mark.parametrize("fun,ref", [
    (special.airy_ai, "-0.25881940379280679840518356018920396347909113835493458221000181"),
    (special.airy_bi, "0.44828835735382635791482371039882839086622679921226206108280878"),
])
def test_airy_initial_slope(fun, ref):
    x = Symbol("airy_x", domain=Reals)
    value = fun(x).derivative(x).substitute({x: 0}).numeric(bits=16).enclosure
    assert exact(ref).element_of(value).always()


@pytest.mark.parametrize("fn", [special.airy_ai, special.airy_bi])
def test_airy_maclaurin_germ_satisfies_the_differential_equation(fn):
    x = Symbol("airy_maclaurin_x")
    polynomial = fn(x).series_expansion(x, up_to=6).without_big_o()
    discrepancy = polynomial.derivative(x).derivative(x) - x * polynomial
    assert discrepancy.series_expansion(x, up_to=4).without_big_o() == exact("0")


def test_airy_ai_encloses_tiny_positive_tail_without_cancellation():
    # mpmath at 90 decimal digits.
    reference = exact("2.6344821520881844895505525695264981561357699671812769776961258611488912362e-291")
    assert reference.element_of(special.airy_ai(100).numeric(bits=24).enclosure).always()


def test_airy_is_continuous_at_nonzero_finite_arguments():
    x = Symbol("airy_finite_limit_x")
    assert special.airy_ai(x).limit(x, to=-4) == special.airy_ai(-4)


@pytest.mark.parametrize("fn,grows", [(special.airy_ai, False), (special.airy_bi, True)])
def test_airy_positive_ray_distinguishes_decaying_and_growing_solutions(fn, grows):
    from verin import infinity

    x = Symbol("airy_ray_x", domain=Reals)
    assert fn(2*x).limit(x, to=infinity) == (infinity if grows else exact("0"))
