"""Complete gamma and the analytic logarithm of gamma use different domains."""

import pytest

from verin import I, Undefined, exact, special


# Γ(1/2)=√π; the functional equation gives Γ(-1/2)=-2√π.
@pytest.mark.parametrize(
    "x, value", [
        ("0.5", "1.772453850905516027298167483341145182797549456122387128214"),
        ("-0.5", "-3.544907701811032054596334966682290365595098912244774256428"),
    ]
)
def test_complete_gamma_encloses_on_both_real_rays(x, value):
    interval = special.gamma_function(exact(x)).numeric(bits=40).enclosure
    assert exact(value).element_of(interval).always()


def test_complete_gamma_does_not_enclose_a_pole():
    with pytest.raises(Undefined):
        special.gamma_function(-2).numeric(bits=40)


def test_log_gamma_branch_is_not_the_principal_log_of_gamma():
    # Γ(1/2 + 8i) has argument after analytic continuation outside (-π, π].
    # mpmath 1.3.0 loggamma, 75 digits (not log(gamma(...))).
    z = exact("0.5") + 8 * I
    rect = special.log_gamma(z).numeric(bits=40).enclosure
    assert exact("-11.647432081154500212070317748443191986").element_of(rect.real).always()
    assert exact("8.640745437702365125758224711508285471").element_of(rect.imaginary).always()



# At 1, ψ = -Euler's constant and ψ₁ = π²/6. At -1/2 use the digamma recurrence.
@pytest.mark.parametrize("x, order, reference", [
    ("1", 0, "-0.577215664901532860606512090082402431"),
    ("1", 1, "1.644934066848226436472415166646025189"),
    ("-0.5", 0, "0.0364899739785765205590236670012444328"),
])
def test_polygamma_encloses_off_its_poles(x, order, reference):
    enclosure = special.polygamma(exact(x), order=order).numeric(bits=40).enclosure
    assert exact(reference).element_of(enclosure).always()


def test_trigamma_has_a_pole_at_negative_integers():
    with pytest.raises(Undefined):
        special.polygamma(-2, order=1).numeric(bits=32)


@pytest.mark.parametrize("derivative, reference", [
    (lambda x: special.gamma_function(x).derivative(x), "-0.57721566490153286060651209008"),
    (lambda x: special.log_gamma(x).derivative(x), "-0.57721566490153286060651209008"),
    (lambda x: special.polygamma(x, order=0).derivative(x), "1.6449340668482264364724151666"),
])
def test_complete_gamma_family_chain_rules(derivative, reference):
    from verin import Symbol

    x = Symbol("gamma_argument")
    enclosure = derivative(x).substitute({x: 1}).numeric(bits=36).enclosure
    assert exact(reference).element_of(enclosure).always()
