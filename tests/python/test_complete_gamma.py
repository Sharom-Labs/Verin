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

