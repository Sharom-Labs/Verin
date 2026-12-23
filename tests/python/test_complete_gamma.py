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


@pytest.mark.parametrize("x, order, value", [
    ("1", 1, "pi**2/6"),
    ("2", 2, "-2*(zeta_function(3) - 1)"),
    ("-1/2", 0, "polygamma(1, 0) + 2 - 2*log(2)"),
])
def test_polygamma_has_exact_values_without_evaluating_an_enclosure(x, order, value):
    from verin import Expression

    equal = special.polygamma(Expression.parse(x), order=order) == Expression.parse(value)
    assert equal


def test_polygamma_printed_math_preserves_both_arguments():
    from verin import Expression

    value = special.polygamma(exact("1.25"), order=2)
    assert Expression.parse(str(value)) == value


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


@pytest.mark.parametrize("source, value", [
    ("gamma_function(6)", "120"),
    ("gamma_function(-3/2)", "4*sqrt(pi)/3"),
    ("gamma_function(5/2)", "3*sqrt(pi)/4"),
    ("log_gamma(1)", "0"),
    ("log_gamma(2)", "0"),
])
def test_complete_gamma_exact_values(source, value):
    from verin import Expression

    assert Expression.parse(source) == Expression.parse(value)


def test_complete_gamma_reflection_encloses_past_the_shift_limit():
    # mpmath 1.4.1, 100 decimal digits. More than 1024 shifts would be needed.
    reference = exact("-1.4434849671311210911407594511863347893002635894522478501263122508862276784697e-2870")
    enclosure = special.gamma_function(exact("-1100.25")).numeric(bits=24).enclosure
    assert reference.element_of(enclosure).always()


@pytest.mark.parametrize("side", [-1, 1])
def test_log_gamma_reflection_keeps_the_unwrapped_imaginary_part(side):
    # mpmath 1.4.1 loggamma, 90 working digits, and conjugation symmetry.
    z = exact("-2050.25") + side * I/2
    rect = special.log_gamma(z).numeric(bits=24).enclosure
    assert exact("-13588.841940727150437296415008380536263801420622432016497419834989").element_of(rect.real).always()
    expected = exact("-6438.851340958444354265037496779064776284915335004451321560834490") * side
    assert expected.element_of(rect.imaginary).always()


@pytest.mark.parametrize("order, reference", [
    (0, "10.767553522380134690759803209984447649281445852040779104805585912"),
    (1, "19.738721175710261776755204127864587160961096690147992727779278707458"),
    (2, "124.025106483419712675153700765408131144848087895440032146444676193262"),
])
def test_polygamma_reflection_encloses_past_the_shift_limit(order, reference):
    # mpmath 1.4.1, 90-digit working precision; x needs over 1024 shifts.
    x = exact("-2050.25")
    enclosure = special.polygamma(x, order=order).numeric(bits=24).enclosure
    assert exact(reference).element_of(enclosure).always()


@pytest.mark.parametrize("center, residue", [(0, 1), (-1, -1), (-2, "1/2")])
def test_gamma_laurent_expansion_at_its_poles(center, residue):
    from verin import Expression, Symbol

    x = Symbol("gamma_laurent_x")
    s = special.gamma_function(x).series_expansion(x, at=center, up_to=0)
    assert s.coefficient_of(power=(x - center)**(-1)) == Expression.parse(str(residue))


def test_gamma_finite_limit_is_the_exact_continuous_value():
    from verin import Expression, Symbol

    x = Symbol("gamma_limit_x")
    at = Expression.parse("-3/2")
    assert special.gamma_function(x).limit(x, to=at) == Expression.parse("4*sqrt(pi)/3")


@pytest.mark.parametrize("function", [special.gamma_function, special.log_gamma])
def test_complete_gamma_family_grows_along_the_positive_ray(function):
    from verin import Symbol, infinity

    x = Symbol("complete_gamma_positive_tail_x")
    assert function(x).limit(x, to=infinity) == infinity


@pytest.mark.parametrize("side, sign", [("right", -1), ("left", 1)])
def test_gamma_limit_at_a_pole_keeps_the_side(side, sign):
    from verin import Symbol, infinity

    x = Symbol("gamma_limit_at_pole_x")
    assert special.gamma_function(x).limit(x, to=-1, side=side) == sign * infinity


@pytest.mark.parametrize("order, exponent, value", [(0, -1, -1), (1, -2, 1), (2, -3, -2)])
def test_polygamma_laurent_expansion_at_negative_integer(order, exponent, value):
    from verin import Integer, Symbol

    x = Symbol("polygamma_laurent_x")
    s = special.polygamma(x, order=order).series_expansion(x, at=-1, up_to=0)
    assert s.coefficient_of(power=(x + 1)**exponent) == Integer(value)


def test_log_gamma_has_a_real_logarithmic_expansion_at_zero_from_the_right():
    from verin import Symbol, log

    x = Symbol("log_gamma_series_x")
    s = special.log_gamma(x).series_expansion(x, up_to=0, side="right")
    assert s.without_big_o() == -log(x)


@pytest.mark.parametrize("side", [-1, 1])
@pytest.mark.parametrize("pole", [0, -1])
def test_log_gamma_lateral_pole_jet_preserves_the_unwrapped_phase(side, pole):
    from verin import Expression, Symbol, log

    t = Symbol("log_gamma_lateral_pole_t")
    result = special.log_gamma(pole + side*I*t).series_expansion(t, up_to=0, side="right")
    pi = Expression.parse("pi")
    # The vanishing factor contributes ±iπ/2; each of the negative
    # factors in the gamma recurrence contributes another ±iπ.
    assert result.without_big_o() == -log(t) - side*(1 - 2*pole)*I*pi/2


@pytest.mark.parametrize("side", [-1, 1])
def test_log_gamma_lateral_regular_center_has_boundary_value(side):
    from verin import Symbol

    t = Symbol("log_gamma_lateral_regular_t")
    fun = special.log_gamma(-exact("0.5") + side*I*t)
    result = fun.series_expansion(t, up_to=0, side="right").without_big_o()
    value = result.numeric(bits=14).enclosure
    # Half-integer gamma norm and the unwrapped phase on each boundary.
    assert exact("1.265512123484645396488945797134705923899147540817911039877491545").element_of(value.real).always()
    pi = exact("3.141592653589793238462643383279502884197169399375105820974944592")
    assert (-side*pi).element_of(value.imaginary).always()
