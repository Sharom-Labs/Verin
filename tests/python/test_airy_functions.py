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
