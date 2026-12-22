"""Certified zeta/polylogarithm values, parameter semantics and branch guards."""

import pytest

from verin import I, Symbol, Undefined, exact, special


def test_zeta_default_is_the_riemann_value():
    # ζ(2)=π²/6; ζ(2, 2) differs by exactly one.
    s = 2
    assert special.zeta_function(s) == special.zeta_function(s, a=1)
    with pytest.raises(TypeError):
        special.zeta_function(s, 2)
    for expr, value in [
        (special.zeta_function(s), "1.64493406684822643647241516664602518921894990"),
        (special.zeta_function(s, a=2), "0.64493406684822643647241516664602518921894990"),
    ]:
        assert exact(value).element_of(expr.numeric(bits=40).enclosure).always()


def test_hurwitz_zeta_complex_shape_uses_principal_powers():
    # Independent mpmath 1.3.0 reference, 75 digits.
    s = exact("2.25") + I / 2
    a = exact("0.75") + I / 4
    rect = special.zeta_function(s, a=a).numeric(bits=36).enclosure
    assert exact("2.046747527690980810173385368355337871447081").element_of(rect.real).always()
    assert exact("-1.52780419867864276652988087495682415303388").element_of(rect.imaginary).always()


def test_hurwitz_differentiation_in_a_at_order_zero():
    a = Symbol("a")
    derivative = special.zeta_function(0, a=a).derivative(a)
    assert derivative.substitute({a: 2}) == exact("-1")
    with pytest.raises(Undefined):
        derivative.substitute({a: -1})


def test_zeta_pole_is_not_a_finite_value():
    with pytest.raises(Undefined):
        special.zeta_function(1).numeric(bits=40)


def test_dilogarithm_interior_and_removable_derivative_at_zero():
    with pytest.raises(TypeError):
        special.polylog(1, 2)
    with pytest.raises(TypeError):
        special.polylog(1)
    # Independent mpmath 1.3.0 reference, 75 digits.
    interval = special.polylog(exact("0.5"), order=2).numeric(bits=40).enclosure
    assert exact("0.582240526465012505902656320159680108744198").element_of(interval).always()
    z = Symbol("z")
    derivative = special.polylog(z, order=2).derivative(z)
    assert derivative.substitute({z: 0}) == exact("1")
    with pytest.raises(Undefined):
        derivative.substitute({z: 2})


def test_riemann_zeta_derivative_applies_chain_rule_and_preserves_pole():
    t = Symbol("t")
    slope = special.zeta_function(t).derivative(t)
    composite = special.zeta_function(2 * t).derivative(t)
    assert composite.substitute({t: 2}) == 2 * slope.substitute({t: 4})
    with pytest.raises(Undefined):
        slope.substitute({t: 1})
