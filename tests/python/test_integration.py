"""`integrate` from Python: the generated method, `method=`, the
unevaluated result, and its derivative. The mathematics is tested in Rust
(crates/integration/tests)."""

import pytest

from verin import Expression, InvalidArgument, Reals, Symbol

x = Symbol("x")
r = Symbol("r", domain=Reals)


def test_a_polynomial():
    assert str((x**2 + 3 * x + 1).integrate(x)) == "x³/3 + 3·x²/2 + x"


def test_a_logarithm_follows_the_domain():
    assert str((1 / x).integrate(x)) == "log(x)  (¬(x ∈ NonpositiveReals))"
    assert str((1 / r).integrate(r)) == "log(|r|)  (r ≠ 0)"


def test_conjugate_residues_along_the_reals():
    assert str((1 / (r**2 + 1)).integrate(r)) == "arctan(r)"


def test_a_symbolic_exponent_is_a_case_split():
    n = Symbol("n")
    assert str((r**n).integrate(r)) == (
        "Piecewise(((r^(n + 1)/(n + 1)  (r ≠ 0, n + 1 ≠ 0)), n ≠ -1), otherwise=log(|r|))"
    )


def test_unevaluated_and_partial_answers():
    e = Expression.parse("exp(sin(x))")
    result = e.integrate(x)
    assert str(result) == "integral(exp(sin(x)), x)"
    assert not result.is_complete()
    assert result.derivative(x) == e
    assert (x**2).integrate(x).is_complete()


def test_method():
    e = Expression.parse("(x + 1)**2")
    assert str(e.integrate(x, method="power_rule")) == "integral((x + 1)², x)"
    assert str(e.integrate(x, method="hermite")) == "x³/3 + x² + x"
    with pytest.raises(InvalidArgument):
        e.integrate(x, method="hermit")


def test_unevaluated_integral_keeps_the_integrand_and_differential_in_pretty():
    e = Expression.parse("(x + 1)^2").integrate(x, method="power_rule")
    upper, baseline = e.to_text("pretty").splitlines()
    assert upper.strip() == "2"
    assert baseline == "∫ (x + 1)  dx"
    assert e.to_latex() == r"\int \left(x + 1\right)^{2}\,\mathrm{d}x"


def test_unevaluated_definite_integral_labels_bounds_and_differential():
    y = Symbol("y")
    value = (x**x).integrate(x, over=(0, y))
    pretty = value.to_text("pretty")
    assert "∫" in pretty and "dx" in pretty
    assert pretty.index("y") < pretty.index("∫") < pretty.rindex("0")
    latex = value.to_latex()
    assert r"\int_{0}^{y}" in latex and r"\mathrm{d}x" in latex


@pytest.mark.parametrize("arg, rate", [
    ("x*exp(x)", "1+1/x"),
    ("(x+1)*exp(x^2)", "2*x+1/(x+1)"),
    ("(1+x^2)*exp(1/x)", "-1/x^2+2*x/(1+x^2)"),
])
def test_descended_logarithm_with_exact_rate_part_is_elementary(arg, rate):
    source = Expression.parse(f"log({arg})*({rate})")
    answer = source.integrate(x, method="risch")
    assert answer.is_complete()
    expected = Expression.parse(f"log({arg})^2/2")
    assert answer.derivative(x) == expected.derivative(x)


@pytest.mark.parametrize("source, derivative_at_two", [
    ("log(p^2+2*p+1)*log(p+1)/(p+1)", "0.804632640541721316"),
    ("log(p+1)^2/p+log(p)*log(p^2+2*p+1)/(p+1)", "1.111141154018830313"),
])
def test_dependent_positive_logarithms_use_exact_coordinates(source, derivative_at_two):
    from verin import PositiveReals, exact

    p = Symbol("p", domain=PositiveReals)
    answer = Expression.parse(source).integrate(p, method="risch")
    assert answer.is_complete()
    # References are 2*log(3)^2/3 and log(3)^2/2 + 2*log(2)*log(3)/3.
    enclosure = answer.derivative(p).substitute({p: 2}).numeric(bits=30).enclosure
    assert exact(derivative_at_two).element_of(enclosure).always()


def test_dependent_composed_exponentials_share_one_coordinate():
    from verin import exact

    source = Expression.parse(
        "1/(1+exp(exp(x))+exp(2*exp(x)))"
        "-x*exp(x)*(exp(exp(x))+2*exp(exp(x))^2)/(1+exp(exp(x))+exp(2*exp(x)))^2"
    )
    answer = source.integrate(x, method="risch")
    assert answer.is_complete()
    derivative_at_zero = answer.derivative(x).substitute({x: 0})
    # Independent reference for 1/(1+e+e²).
    assert exact("0.09003057317038045799802210150").element_of(derivative_at_zero.numeric(bits=30).enclosure).always()


def test_risch_extracts_a_positive_logarithmic_factor_from_a_composed_exponential():
    from verin import exact

    t = "exp(exp(r))"
    u = "exp(exp(r)+log(1+exp(r)))"
    d = f"1+{t}+{u}"
    source = Expression.parse(f"1/({d})-r*exp(r)*({t}+(1+1/(1+exp(r)))*{u})/({d})^2")
    answer = source.integrate(r, method="risch")
    assert answer.is_complete()
    enclosure = answer.derivative(r).substitute({r: 0}).numeric(bits=28).enclosure
    assert exact("0.10923177257303593").element_of(enclosure).always()


def test_dependent_composed_logarithms_share_one_positive_coordinate():
    from verin import exact

    source = Expression.parse("log(1+2*exp(r)+exp(r)^2)*log(1+exp(r))*exp(r)/(1+exp(r))")
    answer = source.integrate(r, method="risch")
    assert answer.is_complete()
    interval = answer.derivative(r).substitute({r: 0}).numeric(bits=30).enclosure
    assert exact("0.4804530139182014246671").element_of(interval).always()


@pytest.mark.parametrize("nested, reference", [
    (True, "3.9262968137711723962"),
    (False, "3.2559431713767022208"),
])
def test_risch_removes_a_rational_rate_at_primitive_infinity(nested, reference):
    from verin import PositiveReals, exact

    u = Symbol("risch_positive_coordinate", domain=PositiveReals)
    v = "risch_positive_coordinate+1"
    a = f"log({v})"
    arg = f"2+{a}" if nested else "2+risch_positive_coordinate"
    darg = f"1/({v})" if nested else "1"
    t = f"log({arg})"
    source = Expression.parse(
        f"exp(({a}*{t}+1)/{t})*({a}*(1/({v})-({darg})/(({arg})*{t}^2))+1/({v}))"
    )
    answer = source.integrate(u, method="risch")
    assert answer.is_complete()
    interval = answer.derivative(u).substitute({u: 1}).numeric(bits=26).enclosure
    assert exact(reference).element_of(interval).always()


def test_risch_reduces_a_repeated_pole_in_a_lower_exponential():
    from verin import exact

    source = Expression.parse("exp(r)/((2+exp(r))*(1+exp(r))^13)-13*exp(r)*log(2+exp(r))/(1+exp(r))^14")
    answer = source.integrate(r, method="risch")
    assert answer.is_complete()
    enclosure = answer.derivative(r).substitute({r: 0}).numeric(bits=30).enclosure
    assert exact("-0.0008310115408946996656").element_of(enclosure).always()


@pytest.mark.parametrize(("source", "reference"), [
    ("exp(1/(1+log(r)))*(exp(r)*log(r)^2+(exp(r)+2)*log(r)*(2-log(r)/(1+log(r))^2)/r)",
     "16.73564690829352354378249"),
    ("exp(1/(1+log(r)))*(((1+2*r)*exp(r)*exp(r^2)+exp(r))*log(r)^2+(exp(r)*exp(r^2)+exp(r)+2)*log(r)*(2-log(r)/(1+log(r))^2)/r)", "2209.88198904460413112777"),
    ("exp(1/(1+log(r*exp(exp(r)))))*(((1+exp(r))*exp(exp(r))*exp(r)+exp(r))*log(r*exp(exp(r)))^2+(exp(exp(r))*exp(r)+exp(r)+2)*log(r*exp(exp(r)))*(2-log(r*exp(exp(r)))/(1+log(r*exp(exp(r))))^2)*(1/r+exp(r)))", "8935506.90548655599520013973"),
    ("exp(1/(1+log(r*exp(1/(1+exp(r))))))*(((1-exp(r)/(1+exp(r))^2)*exp(1/(1+exp(r)))*exp(r)+exp(r))*log(r*exp(1/(1+exp(r))))^2+(exp(1/(1+exp(r)))*exp(r)+exp(r)+2)*log(r*exp(1/(1+exp(r))))*(2-log(r*exp(1/(1+exp(r))))/(1+log(r*exp(1/(1+exp(r)))))^2)*(1/r-exp(r)/(1+exp(r))^2))", "34.3010834546791054198346833"),
    ("exp(1/(1+log((r+2)*exp(1/(1+log(r+1))))))*(((exp(1/(1+log(r+1)))*(1-1/(1+log(r+1)))+1)/(r+1))*log((r+2)*exp(1/(1+log(r+1))))^2+(exp(1/(1+log(r+1)))*(1+log(r+1))+log(r+1)+2)*log((r+2)*exp(1/(1+log(r+1))))*(2-log((r+2)*exp(1/(1+log(r+1))))/(1+log((r+2)*exp(1/(1+log(r+1)))))^2)*(1/(r+2)-1/((r+1)*(1+log(r+1))^2)))", "8.31119568001941054245198840"),
    ("exp(1/(1+log((r+2)*exp(r^2+1/(1+log(r+1))))))*((exp(r^2+1/(1+log(r+1)))*(2*r*(1+log(r+1))+(1-1/(1+log(r+1)))/(r+1))+1/(r+1))*log((r+2)*exp(r^2+1/(1+log(r+1))))^2+(exp(r^2+1/(1+log(r+1)))*(1+log(r+1))+log(r+1)+2)*log((r+2)*exp(r^2+1/(1+log(r+1))))*(2-log((r+2)*exp(r^2+1/(1+log(r+1))))/(1+log((r+2)*exp(r^2+1/(1+log(r+1)))))^2)*(1/(r+2)+2*r-1/((r+1)*(1+log(r+1))^2)))", "39936.0107848419836880558389"),
    ("exp(1/(1+log((r+2)*exp(log(1+exp(r))/2+1/(1+log(1+exp(r)))))))*((exp(log(1+exp(r))/2+1/(1+log(1+exp(r))))*(1+log(1+exp(r)))*((1/2-1/(1+log(1+exp(r)))^2)*(exp(r)/(1+exp(r))))+(exp(log(1+exp(r))/2+1/(1+log(1+exp(r))))+1)*(exp(r)/(1+exp(r))))*log((r+2)*exp(log(1+exp(r))/2+1/(1+log(1+exp(r)))))^2+(exp(log(1+exp(r))/2+1/(1+log(1+exp(r))))*(1+log(1+exp(r)))+log(1+exp(r))+2)*log((r+2)*exp(log(1+exp(r))/2+1/(1+log(1+exp(r)))))*(2-log((r+2)*exp(log(1+exp(r))/2+1/(1+log(1+exp(r)))))/(1+log((r+2)*exp(log(1+exp(r))/2+1/(1+log(1+exp(r))))))^2)*(1/(r+2)+((1/2-1/(1+log(1+exp(r)))^2)*(exp(r)/(1+exp(r))))))", "152.566122985459816986909678"),
])
def test_affine_risch_modes_descend_to_lower_exponentials(source, reference):
    from verin import exact

    source = Expression.parse(source)
    answer = source.integrate(r, method="risch")
    assert answer.is_complete()
    enclosure = answer.derivative(r).substitute({r: 2}).numeric(bits=26).enclosure
    assert exact(reference).element_of(enclosure).always()


@pytest.mark.slow
def test_risch_keeps_an_exponential_resonance_near_the_input_degree():
    from verin import exact

    source = Expression.parse("-exp(-129*r+1/(1+exp(r)))*exp(r)^130/(1+exp(r))^2")
    answer = source.integrate(r, method="risch")
    assert answer.is_complete()
    enclosure = answer.derivative(r).substitute({r: 0}).numeric(bits=30).enclosure
    assert exact("-0.4121803176750320367121627").element_of(enclosure).always()


def test_risch_keeps_high_degree_exponential_modes():
    from verin import exact

    source = Expression.parse("exp(r^2+1/(1+exp(r)))*((exp(r)^129+1)*(2*r-exp(r)/(1+exp(r))^2)+129*exp(r)^129)")
    answer = source.integrate(r, method="risch")
    assert answer.is_complete()
    enclosure = answer.derivative(r).substitute({r: 0}).numeric(bits=30).enclosure
    assert exact("211.86068328496648").element_of(enclosure).always()


def test_risch_normalizes_mixed_exponential_arguments():
    from verin import exact

    t = "exp(r^2)"
    u = f"exp(r+{t})"
    v = f"exp(r)*exp({t})"
    d = f"1+{u}+{v}"
    source = Expression.parse(f"1/({d})-r*(1+2*r*{t})*({u}+{v})/({d})^2")
    answer = source.integrate(r, method="risch")
    assert answer.is_complete()
    enclosure = answer.derivative(r).substitute({r: 0}).numeric(bits=25).enclosure
    assert exact("0.15536240349696360679").element_of(enclosure).always()


def test_risch_combines_fractional_logarithmic_gauges():
    from verin import PositiveReals, exact

    x = Symbol("risch_positive_coordinate", domain=PositiveReals)
    u = "risch_positive_coordinate"
    b = f"log({u}+1)"
    t = f"log(({u}+1)*({u}+2)^2)"
    rate = f"1/({u}+1)+1/({u}+2)-(1/({u}+1)+2/({u}+2))/{t}^2"
    source = Expression.parse(f"exp(({b}*{t}+{t}^2+2)/(2*{t}))*(1/({u}+1)+{b}*({rate}))")
    answer = source.integrate(x, method="risch")
    assert answer.is_complete()
    interval = answer.derivative(x).substitute({x: 1}).numeric(bits=26).enclosure
    assert exact("8.317606184018909695").element_of(interval).always()


@pytest.mark.parametrize("m, reference", [
    (0, "-18.612416827913948"),
    (1, "-0.02572090262105006"),
    (2, "0.26655245377186169"),
])
def test_risch_descends_a_fractional_logarithmic_rate_through_a_primitive(m, reference):
    from verin import PositiveReals, exact

    x = Symbol("risch_positive_coordinate", domain=PositiveReals)
    u = "risch_positive_coordinate"
    s = f"log({u}+1)"
    a = f"(1+{s}^2)"
    t = f"log(({u}+2)^{m}*{a})"
    dt = f"({m}/({u}+2)+2*{s}/(({u}+1)*{a}))"
    b = m // 2
    source = Expression.parse(
        f"exp(1/{t}-{t}/2)*({u}+2)^{b}*(1/(({u}+1)*{a})+({b}-{m}/2)*{s}/({u}+2)-{s}*{dt}/{t}^2)"
    )
    answer = source.integrate(x, method="risch")
    assert answer.is_complete()
    enclosure = answer.derivative(x).substitute({x: 1}).numeric(bits=26).enclosure
    assert exact(reference).element_of(enclosure).always()


def test_risch_normalizes_mixed_rational_and_composed_logarithms():
    from verin import exact

    source = Expression.parse(
        "(log((1+r^2)*(1+exp(r)))-log(1+r^2)+log(1+exp(r)))*exp(r)/(1+exp(r))"
    )
    answer = source.integrate(r, method="risch")
    assert answer.is_complete()
    value = answer.derivative(r).substitute({r: 0})
    interval = (value - Expression.parse("log(2)")).numeric(bits=26).enclosure
    assert exact("0").element_of(interval).always()


def test_risch_pairs_algebraic_residues_with_variable_coefficients():
    source = Expression.parse("(exp(r)+1)/(exp(r)^3+3*r*exp(r)^2+(3*r^2+1)*exp(r)+r^3+r+1)")
    answer = source.integrate(r, method="risch")
    assert answer.is_complete()
    result = answer.derivative(r).substitute({r: 0}).numeric(bits=20).enclosure
    assert Expression.parse("2/3").element_of(result).always()


def test_risch_descends_a_fractional_logarithmic_rate_through_exponentials():
    from verin import exact

    t = "exp(exp(r))"
    ell = f"log(1+{t})"
    wave = f"exp(r+{ell}/2+1/(1+{ell}))"
    source = Expression.parse(f"(1+r*(1+(1/2-1/(1+{ell})^2)*exp(r)*{t}/(1+{t})))*{wave}")
    answer = source.integrate(r, method="risch")
    assert answer.is_complete()
    enclosure = answer.derivative(r).substitute({r: 0}).numeric(bits=28).enclosure
    assert exact("2.971066232390092").element_of(enclosure).always()


@pytest.mark.parametrize(("source", "reason"), [
    ("log(x)**2/(x+1)", "simple-pole"),
    ("1/(1+log(x)^13)", "normal-pole residue"),
    ("x*exp(exp(x))", "Risch differential equation"),
    ("2^(x^2)", "Risch differential equation"),
    ("exp(pi*x^2)", "Risch differential equation"),
    ("exp(pi/x)", "Risch differential equation"),
    ("exp(2^(1/3)*x^2)", "Risch differential equation"),
    ("(1+x^128*(129*(1+x^2)^2-2*x^2)/(1+x^2)^2)*exp(1/(1+x^2))", "Risch differential equation"),
    ("((2+exp(x^2))^14+(2+exp(x^2))-28*x*(x+1)*exp(x^2))/(2+exp(x^2))^15", "normal-pole residue"),
    ("exp(x+log(1+exp(exp(x)))/2+1/(1+log(1+exp(exp(x)))))/(1+log(1+exp(exp(x))))", "Risch differential equation"),
    ("log(1+exp(x))**2/(2+exp(x))", "limited logarithmic equation"),
    ("exp(1/log(1+log(x+1)^4)-log(1+log(x+1)^4)/2)/((x+1)*(1+log(x+1)^4))",
     "Risch differential equation"),
    ("exp(1/log((x+2)*(1+log(x+1)^2))-log((x+2)*(1+log(x+1)^2))/2)/((x+1)*(1+log(x+1)^2))",
     "Risch differential equation"),
])
def test_risch_obstruction_is_reachable_from_the_incomplete_part(source, reason):
    from verin import Attempt

    result = Expression.parse(source).integrate(x, method="risch")
    (part,) = result.incomplete_parts()
    (attempt,) = part.attempts
    assert isinstance(attempt, Attempt)
    assert attempt.method == "risch"
    assert attempt.outcome == "not elementary"
    assert reason in attempt.reason


def test_risch_reduces_algebraic_constant_coefficients_before_bounding_degree():
    source = Expression.parse(
        "exp(sqrt(2)*x^2)*(1+2*sqrt(2)*x^2+((1+sqrt(2))^2-3-2*sqrt(2))*x^7)"
    )
    answer = source.integrate(x, method="risch")
    assert answer.is_complete()
    assert answer.derivative(x).expand() == source.expand()


@pytest.mark.parametrize(("source", "value_at_zero"), [
    ("(1+exp(r))/sqrt(r+exp(r))", "2"),
    ("(1+exp(r))/(r+exp(r))^(2/3)", "2"),
    ("(1+exp(r))/(sqrt(r+exp(r))*(1+sqrt(r+exp(r))))", "1"),
])
def test_risch_pulls_back_rational_differentials_in_a_transcendental_radical(source, value_at_zero):
    from verin import exact

    result = Expression.parse(source).integrate(r, method="risch")
    assert result.is_complete()
    # At zero the radicand is one and its derivative is two.
    actual = result.derivative(r).substitute({r: 0}).numeric(bits=32).enclosure
    assert exact(value_at_zero).element_of(actual).always()


def test_risch_keeps_the_constant_mode_when_an_exact_rate_decays_at_infinity():
    # The primitive's rational coefficient tends to 1, even though it
    # cannot be determined by the leading degree of its derivative.
    source = Expression.parse(
        "exp(sqrt(2)/(1+x^2))*(1-x^2-2*sqrt(2)*x*(1+x+x^2)/(1+x^2))/(1+x^2)^2"
    )
    answer = source.integrate(x, method="risch")
    assert answer.is_complete()
    reference = Expression.parse("exp(sqrt(2)/(1+x^2))*(1+x+x^2)/(1+x^2)")
    assert answer.derivative(x) == reference.derivative(x)


def test_risch_decides_a_polynomial_rate_over_a_selected_algebraic_root():
    t = Symbol("t")
    c = (t**3 - t - 1).root_of(t, 0)
    value = Expression.parse("exp(t*x^2)").substitute({t: c})
    (part,) = value.integrate(x, method="risch").incomplete_parts()
    (attempt,) = part.attempts
    assert attempt.outcome == "not elementary"
    assert "Risch differential equation" in attempt.reason


def test_risch_integrates_a_constant_base_raised_to_a_logarithm():
    source = Expression.parse("2^log(r)/r")
    answer = source.integrate(r, method="risch")
    assert answer.is_complete()
    assert answer.derivative(r).evaluate() == Expression.parse("exp(log(2)*log(r))/r")


def test_risch_explains_a_non_elementary_positive_variable_power():
    from verin import PositiveReals

    t = Symbol("risch_positive_power", domain=PositiveReals)
    result = (t**t).integrate(t, method="risch")
    (part,) = result.incomplete_parts()
    (attempt,) = part.attempts
    assert (attempt.method, attempt.outcome) == ("risch", "not elementary")
    assert "Risch differential equation" in attempt.reason


def test_risch_explains_a_non_elementary_absolute_logarithm():
    value = Expression.parse("log(abs(r^2-1))^2").integrate(r, method="risch")
    (part,) = value.incomplete_parts()
    (attempt,) = part.attempts
    assert (attempt.method, attempt.outcome) == ("risch", "not elementary")
    assert "simple-pole part" in attempt.reason


def test_transcendental_method():
    e = Expression.parse("x * exp(x)")
    assert e.integrate(x, method="risch") == Expression.parse("(x - 1)*exp(x)")
    assert not e.integrate(x, method="hermite").is_complete()
    assert not Expression.parse("exp(-x**2)").integrate(x, method="risch").is_complete()


@pytest.mark.parametrize("power", range(5))
def test_differentiating_a_variable_upper_bound_recovers_the_integrand(power):
    upper = Symbol("upper", domain=Reals)
    integrand = 3 * r**power - r + 2
    definite = integrand.integrate(r, over=(-1, upper))
    assert definite.is_deferred
    assert definite.derivative(upper) == integrand.substitute({r: upper})


@pytest.mark.parametrize("bounds", [(-2, -1, 3), (4, 1, -2), (3, -1, 2), (2, 2, 3)])
def test_adjacent_oriented_integrals_are_additive(bounds):
    a, b, c = bounds
    integrand = 2 * r**4 - 3 * r**2 + r - 2
    across = integrand.integrate(r, over=(a, c)).evaluate()
    left = integrand.integrate(r, over=(a, b)).evaluate()
    right = integrand.integrate(r, over=(b, c)).evaluate()
    assert across == left + right


def test_definite_binders_round_trip_and_keep_the_bounds_free():
    from verin import Interval

    other = Symbol("quadrature_variable", domain=Reals)
    a = Expression.parse("exp(-r²)").integrate(r, over=(0, r))
    b = Expression.parse("exp(-quadrature_variable²)").integrate(other, over=(0, r))
    assert a == b and hash(a) == hash(b)
    assert a.free_symbols() == [r]
    assert "quadrature_variable" in str(b) and "#1" not in str(b)
    assert eval(repr(b), {"Expression": Expression}) == a
    assert "quadrature" in b.to_latex() and "quadrature_variable" in b.to_text("pretty")
    assert (r**2).integrate(r, over=Interval(0, 1, True, True)) == Expression.parse("1/3")
    assert (r**2).integrate(r, over=Interval(1, 0)) == Expression.parse("0")


def test_an_unsolved_region_retains_all_its_bound_coordinates():
    from verin import Reals

    s = Symbol("region_y", domain=Reals)
    coordinates = Expression.parse("(r, region_y)")
    region = (r + s).integrate(coordinates, over=Reals)
    assert not region.is_complete()
    assert region.free_symbols() == []
    assert "r, region_y" in str(region) and "#1" not in str(region)
    assert Expression.parse(str(region)) == region


@pytest.mark.parametrize("source, bounds, answer", [
    ("1/√r", (0, 1), "2"),
    ("1/r²", (1, "∞"), "1"),
    ("exp(-r)", (0, "∞"), "1"),
    ("1/r²", ("∞", 1), "-1"),
])
def test_improper_integrals_use_independent_one_sided_limits(source, bounds, answer):
    over = tuple(Expression.parse(v) if isinstance(v, str) else v for v in bounds)
    assert Expression.parse(source).integrate(r, over=over) == Expression.parse(answer)


@pytest.mark.parametrize("source, variable, bounds, endpoint", [
    ("1/x", x, (1, "∞"), "∞"),
    ("1/r", r, (-1, 1), "0"),
    ("1/(r² - 1)", r, (-2, 2), "-1"),
    ("exp(2*r-3)*r/(1+r^4)", r, ("-∞", "∞"), "∞"),
])
def test_divergence_reports_a_singular_endpoint_and_never_a_principal_value(source, variable, bounds, endpoint):
    from verin import NoLimit

    over = tuple(Expression.parse(v) if isinstance(v, str) else v for v in bounds)
    answer = Expression.parse(source).integrate(variable, over=over).evaluate()
    assert isinstance(answer, NoLimit) and answer.is_complete()
    assert f"improper_endpoint({endpoint}," in str(answer)
    assert f", {variable}, " in str(answer) and "#1" not in str(answer)
    assert eval(repr(answer), {"Expression": Expression}) == answer


def test_an_undecided_improper_integral_keeps_its_path():
    from verin import infinity

    integrand = Expression.parse("exp(-r²)")
    pending = integrand.integrate(r, over=(0, infinity))
    answer = pending.evaluate()
    assert not answer.is_complete()
    assert answer == pending


def test_half_line_contour_cancels_a_removable_sine_pole_but_not_a_cosine_pole():
    from verin import NoLimit, infinity

    sine = Expression.parse("sin(r)/r").integrate(r, over=(0, infinity)).evaluate()
    assert sine == Expression.parse("pi/2")
    mixed = Expression.parse("sin(r)*(1/r+(1-8*r^2-r^4)/(1+r^2)^3)").integrate(r, over=(0, infinity)).evaluate()
    assert (mixed - Expression.parse("pi/2-1")).expand() == Expression.parse("0")
    cosine = Expression.parse("cos(r)/r").integrate(r, over=(0, infinity)).evaluate()
    assert isinstance(cosine, NoLimit) or not cosine.is_complete()


def test_keyhole_allows_a_removable_logarithmic_pole():
    from verin import NoLimit, infinity

    result = Expression.parse("log(r)/(r^2-1)").integrate(r, over=(0, infinity)).evaluate()
    assert result.is_complete()
    divergent = Expression.parse("log(r)/(r^2-1)^2").integrate(r, over=(0, infinity)).evaluate()
    assert isinstance(divergent, NoLimit) or not divergent.is_complete()


def test_a_definite_integral_respects_the_coordinate_domain():
    from verin import Integer, PositiveReals

    coordinate = Symbol("positive_coordinate", domain=PositiveReals)
    assert coordinate.integrate(coordinate, over=(0, 2)).evaluate() == Integer(2)
    assert not coordinate.integrate(coordinate, over=(-1, 2)).evaluate().is_complete()


@pytest.mark.parametrize("bounds, sign", [((1, 2), 1), ((2, 1), -1)])
def test_definite_integral_carries_parameter_cases_to_the_endpoints(bounds, sign):
    parameter = Symbol("integral_power", domain=Reals)
    result = (r**parameter).integrate(r, over=bounds).evaluate()
    assert result.is_complete()
    assert result.substitute({parameter: Expression.parse("-1")}) == sign * Expression.parse("log(2)")
    assert result.substitute({parameter: Expression.parse("2")}) == sign * Expression.parse("7/3")


def test_a_partial_definite_integral_keeps_its_unevaluated_part():
    gaussian = Expression.parse("exp(-r²)")
    unresolved = gaussian.integrate(r, over=(0, 1))
    result = (r + gaussian).integrate(r, over=(0, 1)).evaluate()
    assert not result.is_complete()
    assert result == unresolved + Expression.parse("1/2")


def test_stopped_definite_integration_retains_its_bounds_and_can_resume():
    from datetime import timedelta

    pending = (r**2).integrate(r, over=(0, 2), budget=timedelta(0))
    stopped = pending.evaluate()
    assert not stopped.is_complete()
    assert str(stopped) == 'incomplete("time limit", integral(r², r, (0, 2)))'
    assert str(pending) == str(stopped)
    assert eval(repr(stopped), {"Expression": Expression}) == stopped
    assert stopped.evaluate() == Expression.parse("8/3")


@pytest.mark.parametrize("bounds, bits, reference", [
    ((0, 1), 35, "0.74682413281242702539946743613185300535449968681"),
    ((0, 1), 60, "0.74682413281242702539946743613185300535449968681"),
    (("-1/2", "3/4"), 53, "1.09152627714395509136192094820665689019331223019"),
    ((1, 0), 40, "-0.74682413281242702539946743613185300535449968681"),
])
def test_numeric_definite_integrals_enclose_independent_quadrature(bounds, bits, reference):
    from verin import exact

    # Independent 48- and 64-point Gauss–Legendre quadratures at 70-digit
    # arithmetic agreed to the digits stored here. The integrator uses
    # interval Taylor coefficients and cannot evaluate this symbolically.
    over = tuple(Expression.parse(v) if isinstance(v, str) else v for v in bounds)
    coordinate = Symbol(f"quadrature_at_{bits}", domain=Reals)
    integral = Expression.parse(f"exp(-{coordinate}²)").integrate(coordinate, over=over)
    enclosure = integral.numeric(bits=bits).enclosure
    value = exact(reference)
    assert value.element_of(enclosure).always()
    assert not (value + Expression.parse(f"1/2^{bits - 3}")).element_of(enclosure).sometimes()
    assert integral.is_deferred and not integral.evaluate().is_complete()


@pytest.mark.parametrize("head, reference", [
    ("sinh", "0.54308063481524377847790562075706168260"),
    ("cosh", "1.17520119364380145688238185059560081516"),
    ("tanh", "0.43378083048302718702649468490012786336"),
])
def test_numeric_definite_integral_supports_hyperbolic_terms(head, reference):
    from verin import exact

    # References on [0, 1] are cosh(1) - 1, sinh(1), and log(cosh(1)).
    integral = Expression.parse(f"{head}(r)").integrate(r, over=(0, 1))
    enclosure = integral.numeric(bits=32).enclosure
    assert exact(reference).element_of(enclosure).always()
    assert not (exact(reference) + exact("0.00000001")).element_of(enclosure).sometimes()


def test_numeric_improper_integral_uses_a_certified_tail():
    from verin import exact, infinity

    value = Expression.parse("exp(-r²)").integrate(r, over=(0, infinity)).numeric(bits=32)
    assert exact("0.88622692545275801364908374167057259").element_of(value.enclosure).always()
    assert (1 / r**2).integrate(r, over=(1, infinity)).numeric(bits=40).enclosure == Expression.parse("Interval(1, 1, false, false)")


@pytest.mark.parametrize(
    "source, endpoints, reference",
    [
        pytest.param("1/(1+r^4)", ("-∞", "∞"), "2.221441469079183123507940495", marks=pytest.mark.slow),
        pytest.param("1/(1+(r-2)^4)", ("-∞", "2"), "1.110720734539591561753970248", marks=pytest.mark.slow),
        ("1/(1+r)^2", ("∞", "0"), "-1"),
    ],
)
def test_certified_quadrature_on_rational_improper_paths(source, endpoints, reference):
    from verin import exact

    over = tuple(Expression.parse(bound) for bound in endpoints)
    integral = Expression.parse(source).integrate(r, over=over)
    value = exact(reference)
    assert value.element_of(integral.numeric(bits=32).enclosure).always()
    assert value.element_of(integral.evaluate().numeric(bits=32).enclosure).always()


@pytest.mark.slow
@pytest.mark.parametrize(
    "source, endpoints, reference",
    [
        ("cos(r)/(1+r^2)", ("0", "∞"), "0.57786367489546085895504659"),
        ("cos(r+pi/3)/(1+r^2)", ("-∞", "∞"), "0.57786367489546085895504659"),
        ("cos(2*r)/(1+r^2)", ("∞", "-∞"), "-0.42516833158763632843912236"),
        ("sin(r)/(1+r)", ("0", "∞"), "0.62144962423581335763926573"),
        ("sin(r)/r", ("0", "∞"), "1.57079632679489661923132169"),
        ("cos(r-pi/2)/r", ("0", "∞"), "1.57079632679489661923132169"),
        ("sin(r)*(1/r+(1-8*r^2-r^4)/(1+r^2)^3)", ("0", "∞"), "0.57079632679489661923132169"),
        ("sin(r-1)/(r-1)", ("-∞", "∞"), "3.14159265358979323846264338"),
        ("exp(-r)/(1+r)", ("0", "∞"), "0.59634736232319407434107850"),
        ("exp(2*r)*(1-r)/(2-r)", ("-∞", "0"), "0.29365435009894416689795424"),
    ],
)
def test_weighted_improper_quadrature_certifies_the_tail(source, endpoints, reference):
    from verin import exact

    # The first two references are pi/(2e) and -pi/e²; the third is
    # cos(1)*(pi/2-Si(1)) + sin(1)*Ci(1). The removable sine cases
    # use the Dirichlet integral, including one with a -1 endpoint
    # contribution. The last two are e*E1(1)
    # and 1/2-e^4*E1(4), using the convergent series at 1 and 4.
    over = tuple(Expression.parse(bound) for bound in endpoints)
    integral = Expression.parse(source).integrate(r, over=over)
    enclosure = integral.numeric(bits=32).enclosure
    assert exact(reference).element_of(enclosure).always()
    assert not (exact(reference) + exact("0.00000001")).element_of(enclosure).sometimes()


@pytest.mark.parametrize("argument, over_left, reference", [
    ("(r^2-1)/(r^2+4)", "-∞", ("-4.7251985001428034", "4.9348022005446790")),
    ("-(r^2-4)/(r^2+4)", "0", ("-0.9232931341672712", "1.4565919222914048")),
    ("(r^2+4)/(r^2-1)^2", "-∞", ("2.5476124098392008", "0")),
])
def test_principal_rational_logarithm_uses_signed_branch_cuts(argument, over_left, reference):
    from verin import exact, infinity

    source = Expression.parse(f"log({argument})/(1+r^2)")
    result = source.integrate(r, over=(Expression.parse(over_left), infinity))
    assert result.is_complete()
    enclosure = result.evaluate().numeric(bits=26).enclosure
    intervals = (enclosure.real, enclosure.imaginary) if reference[1] != "0" else (enclosure,)
    for expected, interval in zip(reference, intervals):
        assert exact(expected).element_of(interval).always()


@pytest.mark.parametrize("argument, density, over_whole_line, reference", [
    ("abs((r-1)/(r+1))", "1/(1+r^2)", True, "7.751569170074955"),
    ("abs((r-1)/(r+1))", "1/(1+r^2)", False, "3.8757845850374775"),
    ("(2*(r-1)/(r+1))^2", "1/(1+r^2)", True, "37.0438273159818"),
    ("abs((r-1)/(r+1))", "1", True, "19.739208802178717"),
])
def test_projective_keyhole_logarithmic_moments(argument, density, over_whole_line, reference):
    from verin import exact, infinity

    source = Expression.parse(f"({density})*log({argument})^2")
    answer = source.integrate(r, over=(-infinity if over_whole_line else 0, infinity))
    assert answer.is_complete()
    assert exact(reference).element_of(answer.evaluate().numeric(bits=26).enclosure).always()


@pytest.mark.parametrize("source, lower, upper, reference", [
    ("log(r/(r+1))^2/(r^2+(r+1)^2)", "0", "∞", "pi^3/16"),
    ("log(abs(r/(r+1)))^2/(r^2+(r+1)^2)", "-∞", "0", "3*pi^3/16"),
    ("(2*r+1)*log(r/(r+1))/(r^2+(r+1)^2)^2", "0", "∞", "-pi/4"),
])
def test_projective_keyhole_ray_starting_at_a_branch_point(source, lower, upper, reference):
    from verin import exact

    over = tuple(Expression.parse(bound) for bound in (lower, upper))
    answer = Expression.parse(source).integrate(r, over=over)
    assert answer.is_complete()
    error = answer.evaluate() - Expression.parse(reference)
    assert exact("0").element_of(error.numeric(bits=26).enclosure).always()


def test_keyhole_with_a_multiple_logarithmic_zero():
    from verin import exact, infinity

    result = Expression.parse("log(r^2)^2/(1+r^2)").integrate(r, over=(0, infinity))
    assert result.is_complete()
    assert exact("15.503138340149910").element_of(result.evaluate().numeric(bits=30).enclosure).always()


@pytest.mark.slow
@pytest.mark.parametrize("source, endpoints, reference", [
    ("log(1+r^2)/(1+r^2)", ("-∞", "∞"), "4.3551721806072043"),
    ("log(1+r^2)/(1+r^2)^2", ("-∞", "∞"), "0.6067897635087056"),
    ("log((r^2+4)/(r^2+9))/(r^2+1)", ("-∞", "∞"), "-1.8075597707680032"),
    ("log(1+(r-3)^2)/(1+(r-3)^2)", ("3", "-∞"), "-2.1775860903036021"),
    ("log((r^2+4)*(r^2+1/4)/(1+r^2)^2)*(1/(1+r^2)+r*(r^2-1)/(1+r^2)^3)", ("0", "∞"), "0.37002631953559895"),
    ("log((r^2+4)/(1+4*r^2))*(r^2+r-1)/(1+r^2)^2", ("0", "∞"), "-1.0471975511965976"),
    ("r*log((r^2+r+1)/(r^2-r+1))/(1+r^2)", ("-∞", "∞"), "3.289868133696452873"),
    ("r*log((r^2+r+1)/(r^2-r+1))/(1+r^2)", ("0", "∞"), "1.644934066848226436"),
])
def test_rational_logarithm_contour_agrees_with_original_integrand_quadrature(source, endpoints, reference):
    from verin import exact

    over = tuple(Expression.parse(endpoint) for endpoint in endpoints)
    pending = Expression.parse(source).integrate(r, over=over)
    assert pending.is_complete()
    expected = exact(reference)
    enclosure = pending.numeric(bits=26).enclosure
    assert expected.element_of(enclosure).always()
    assert not (expected + exact("0.000001")).element_of(enclosure).sometimes()


@pytest.mark.parametrize("source, expected", [
    pytest.param("cos(2*r-2*ray_start)/(1+(2*r-2*ray_start)^2)", "exp(-1)*pi/4", marks=pytest.mark.slow),
    ("exp(ray_start-r)*(r-ray_start+2)/(r-ray_start+1)^2", "1"),
    pytest.param("log(r-ray_start)^2/(1+(r-ray_start)^2)", "pi^3/8", marks=pytest.mark.slow),
])
def test_weighted_rays_can_be_centered_on_an_unknown_real_endpoint(source, expected):
    from verin import infinity

    start = Symbol("ray_start", domain=Reals)
    result = Expression.parse(source).integrate(r, over=(start, infinity))
    assert result.is_complete()
    assert result.evaluate() == Expression.parse(expected)


def test_half_line_fourier_with_positive_frequency():
    from verin import PositiveReals, exact, infinity

    a = Symbol("frequency", domain=PositiveReals)
    source = Expression.parse("cos(frequency*r)/(1+r^2)")
    result = source.integrate(r, over=(0, infinity))
    assert result.is_complete()
    interval = result.evaluate().substitute({a: 1}).numeric(bits=26).enclosure
    assert exact("0.577863674895460858955").element_of(interval).always()


@pytest.mark.parametrize("value, cosine, sine", [
    (-1, "0.577863674895460859", "-0.288931837447730429"),
    (0, "1.570796326794896619", "0"),
    (1, "0.577863674895460859", "0.288931837447730429"),
])
def test_half_line_fourier_with_unknown_frequency_sign(value, cosine, sine):
    from verin import exact, infinity

    a = Symbol("fourier_rate", domain=Reals)
    for source, expected in [
        ("cos(fourier_rate*r)/(1+r^2)", cosine),
        ("r*sin(fourier_rate*r)/(1+r^2)^2", sine),
        ("r*sin(fourier_rate*r)/(1+r^2)", cosine if value > 0 else f"-{cosine}" if value < 0 else "0"),
    ]:
        result = Expression.parse(source).integrate(r, over=(0, infinity))
        assert result.is_complete()
        interval = result.evaluate().substitute({a: value}).numeric(bits=26).enclosure
        assert exact(expected).element_of(interval).always()


@pytest.mark.slow
@pytest.mark.parametrize("source, reference", [
    ("cos(r)*((1-r)/(1+r^2)-2*r*(r^2-3)/(1+r^2)^3)", "1.577863674895460859"),
    ("sin(r)*((r-1)/(1+r^2)-(6*r^2-2)/(1+r^2)^3)", "-0.422136325104539141"),
    ("exp(-2*r)*((1-2*r-r^2)/(1+r^2)^2-2*(1+r)/(1+r^2))", "-1"),
])
def test_half_line_wave_endpoints_agree_with_original_integrand_quadrature(source, reference):
    from verin import exact, infinity

    pending = Expression.parse(source).integrate(r, over=(0, infinity))
    assert pending.is_complete()
    expected = exact(reference)
    assert expected.element_of(pending.evaluate().numeric(bits=24).enclosure).always()
    assert expected.element_of(pending.numeric(bits=23).enclosure).always()


def test_damped_complex_exponential_integrates_a_polynomial_on_a_ray():
    from verin import infinity

    result = Expression.parse("(r^3+1)*exp((-2+3*I)*r)").integrate(r, over=(0, infinity))
    assert result.is_complete()
    # The two Laplace moments are 1/s and 6/s^4 at s = 2-3*I.
    assert result.evaluate().expand() == Expression.parse("(3680+5871*I)/28561").expand()


def test_whole_line_cosine_contour_keeps_symbolic_frequency_and_phase():
    from verin import exact, infinity

    frequency = Symbol("fourier_rate", domain=Reals)
    phase = Symbol("fourier_phase", domain=Reals)
    source = Expression.parse("(1+r)*cos(fourier_rate*r+fourier_phase)/(1+r^2)^2")
    result = source.integrate(r, over=(-infinity, infinity))
    assert result.is_complete()
    enclosure = result.evaluate().substitute({frequency: -2, phase: 1}).numeric(bits=26).enclosure
    assert exact("0.7023459595985433").element_of(enclosure).always()


def test_rational_keyhole_keeps_a_real_symbolic_endpoint():
    from verin import exact, infinity

    endpoint = Symbol("endpoint", domain=Reals)
    pending = Expression.parse("1/(1+r^4)^2").integrate(r, over=(endpoint, infinity))
    assert pending.is_complete()
    value = pending.evaluate().substitute({endpoint: 0}).numeric(bits=24).enclosure
    assert exact("0.8330405509046936").element_of(value).always()


def test_keyhole_admits_a_removable_algebraic_logarithmic_pole():
    from verin import exact, infinity

    answer = Expression.parse("log(2*r^2)/(2*r^2-1)").integrate(r, over=(0, infinity))
    assert answer.is_complete()
    assert exact("3.489432099819439767").element_of(answer.evaluate().numeric(bits=22).enclosure).always()


@pytest.mark.parametrize("whole_line, reference", [
    (True, "4.934802200544679309"),  # pi²/2
    (False, "2.467401100272339655"),  # pi²/4
])
def test_rational_log_contour_indents_removable_poles(whole_line, reference):
    from verin import exact, infinity

    source = Expression.parse("log((r^2+1)/2)/(r^2-1)")
    endpoint = -infinity if whole_line else 0
    answer = source.integrate(r, over=(endpoint, infinity))
    assert answer.is_complete()
    assert exact(reference).element_of(answer.evaluate().numeric(bits=24).enclosure).always()


@pytest.mark.slow
def test_logarithmic_ray_with_rational_boundary_agrees_with_quadrature():
    from verin import exact, infinity

    source = Expression.parse("(1-2*r-r^2)*log((r+2)/(r+3))/(1+r^2)^2")
    pending = source.integrate(r, over=(0, infinity))
    reference = exact("0.172398864370817974")  # 6*log(3/2)/5 - pi/10
    assert pending.is_complete()
    assert reference.element_of(pending.numeric(bits=23).enclosure).always()
    assert reference.element_of(pending.evaluate().numeric(bits=23).enclosure).always()


def test_squared_logarithm_reduces_to_a_rational_keyhole():
    from verin import exact, infinity

    source = Expression.parse("(2*r^4+20*r^3+30*r^2-20*r-12)*log((r+2)/(r+3))^2/(1+r^2)^3")
    answer = source.integrate(r, over=(0, infinity))
    assert answer.is_complete()
    reference = exact("-0.5543073653477055")  # (8*log(2)-9*log(3))/5 + pi/10
    assert reference.element_of(answer.evaluate().numeric(bits=26).enclosure).always()


def test_whole_line_squared_logarithm_reduces_to_rational_residues():
    from verin import infinity

    source = Expression.parse("(-r^6-4*r^4-11*r^2+4)*log((r^2+r+2)/(r^2-r+2))^2/(1+r^2)^4")
    answer = source.integrate(r, over=(-infinity, infinity))
    assert answer.is_complete()
    error = answer.evaluate() - Expression.parse("(9-7*sqrt(7)/2)*pi")
    assert error.expand() == Expression.parse("0")


def test_fourier_contour_accounts_for_both_removable_cosine_poles():
    from verin import infinity

    answer = Expression.parse("cos(pi*r)/(r^2-1/4)").integrate(r, over=(-infinity, infinity))
    assert answer.is_complete()
    assert answer.evaluate() == Expression.parse("-2*pi")


@pytest.mark.slow
@pytest.mark.parametrize("phase, references", [
    (0, ("1.1557273497909217179", "0")),
    (1, ("0.6244421520469090871", "0.9725110311979871808")),
    ("pi/2", ("0", "1.1557273497909217179")),
    ("pi/3", ("0.57786367489546085896", "1.000889244767402")),
])
def test_complex_fourier_quadrature_encloses_both_components(phase, references):
    from verin import exact, infinity

    source = Expression.parse(f"exp(I*(r+{phase}))/(1+r^2)")
    rectangle = source.integrate(r, over=(-infinity, infinity)).numeric(bits=20).enclosure
    for reference, interval in zip(references, (rectangle.real, rectangle.imaginary)):
        assert exact(reference).element_of(interval).always()


@pytest.mark.slow
@pytest.mark.parametrize("source", ["exp(-r)/(r-1)^2", "exp(I*(r-1))/(r-1)"])
def test_weighted_improper_quadrature_refuses_a_nonremovable_pole(source):
    from verin import PrecisionNotReached, infinity

    pending = Expression.parse(source).integrate(r, over=(0, infinity))
    with pytest.raises(PrecisionNotReached):
        pending.numeric(bits=16)


@pytest.mark.parametrize("coordinate, dummy", [("x", "t"), ("t", "u")])
def test_algebraic_residue_binders_in_an_antiderivative_are_readable(coordinate, dummy):
    variable = Symbol(coordinate)
    result = (1 / (variable**5 + 1)).integrate(variable)
    for text in (str(result), repr(result), result.to_latex(), result.to_text("pretty")):
        assert "#1" not in text
    assert f"root(({dummy} ↦" in str(result)
    assert f"root(({dummy} ↦" in repr(result)
    assert Expression.parse(str(result)) == result


def test_a_continuous_unevaluated_integral_differentiates_at_its_variable_endpoint():
    upper = Symbol("gaussian_upper", domain=Reals)
    integrand = Expression.parse("exp(-r²)")
    pending = integrand.integrate(r, over=(0, upper))
    assert pending.derivative(upper) == integrand.substitute({r: upper})
    assert pending.is_deferred
    assert pending.evaluate().derivative(upper) == integrand.substitute({r: upper})
    assert integrand.integrate(r, over=(upper, 0)).derivative(upper) == -integrand.substitute({r: upper})


def test_nested_radical_integrates_without_assuming_x_is_positive_in_advance():
    integrand = Expression.parse("sqrt(r + sqrt(r))")
    primitive = integrand.integrate(r)
    assert primitive.is_complete()
    # The nested radical is outside the power rule alone.
    assert not integrand.integrate(r, method="power_rule").is_complete()


@pytest.mark.parametrize("slope", [-3, -1, 0, 1, 4])
def test_definite_parameter_case_under_a_constant_factor(slope):
    from verin import Integer, exp

    rate = Symbol("definite_rate", domain=Reals)
    upper = Symbol("definite_upper", domain=Reals)
    integrand = 3 * exp(rate * r)
    result = integrand.integrate(r, over=(0, upper)).evaluate()
    assert result.is_complete()
    actual = result.substitute({rate: slope, upper: 2})
    expected = 6 if slope == 0 else 3 * (exp(2 * slope) - 1) / slope
    assert (actual - expected).expand() == Integer(0)


def test_quadratic_radical_reduction_keeps_degenerate_parameter_cases():
    from verin import Integer

    a, b = [Symbol(name, domain=Reals) for name in ("radical_a", "radical_b")]
    integrand = (a * r**2 + b * r + 1) ** Expression.parse("-5/2")
    primitive = integrand.integrate(r)
    assert primitive.is_complete()
    degenerate = primitive.substitute({a: 0, b: 0})
    assert degenerate.derivative(r).equal_to(Integer(1)).always()


def test_fractional_inverse_trig_pullback_is_complete():
    f = Expression.parse("arctan(3*r)^(5/2)/(1+9*r^2)")
    primitive = f.integrate(r)
    assert primitive.is_complete()
    for point in (1, 2):
        assert primitive.derivative(r).substitute({r: point}).equal_to(
            f.substitute({r: point})
        ).always()


def test_fractional_radical_chart_excludes_impossible_degeneracy():
    a = Symbol("mobius_a", domain=Reals)
    f = Expression.parse("sqrt((mobius_a-r)/(mobius_a+r))/r")
    primitive = f.integrate(r)
    assert primitive.is_complete()
    for sign in (-1, 1):
        point = {a: 5 * sign, r: 3 * sign}
        assert primitive.derivative(r).substitute(point).equal_to(
            f.substitute(point)
        ).always()


def test_affine_parts_gives_a_finite_integral_at_zero_and_nonzero_rate():
    rate = Symbol("parts_rate", domain=Reals)
    f = (2 + r) ** 2 * Expression.parse("exp(parts_rate*r)")
    definite = f.integrate(r, over=(0, 1))
    assert definite.is_complete()
    for value, expected in ((0, "19/3"), (1, "5*exp(1)-2")):
        assert definite.substitute({rate: value}).equal_to(
            Expression.parse(expected)
        ).always()


def test_rational_quadratic_keeps_the_repeated_pole_case():
    a, b, c = [Symbol(name, domain=Reals) for name in ("pole_a", "pole_b", "pole_c")]
    f = 1 / (a * r**2 + b * r + c)
    primitive = f.integrate(r)
    assert primitive.is_complete()
    repeated = primitive.substitute({a: 2, b: -4, c: 2})
    assert repeated.derivative(r).substitute({r: 2}).equal_to(
        Expression.parse("1/2")
    ).always()


def test_elementary_binomial_chart_handles_both_signs_of_the_coordinate():
    f = Expression.parse("r^2*(15+r^4)^(1/4)")
    primitive = f.integrate(r)
    assert primitive.is_complete()
    derivative = primitive.derivative(r)
    for point in (-1, 1):
        # Compare after specialization so the correct chart is selected.
        assert derivative.substitute({r: point}).equal_to(f.substitute({r: point})).always()


def test_euler_chart_without_a_small_rational_point():
    f = Expression.parse("sqrt(r^2+20)/(r+2)^2")
    primitive = f.integrate(r)
    assert primitive.is_complete()
    assert primitive.derivative(r).substitute({r: 4}).equal_to(
        Expression.parse("1/6")
    ).always()


def test_rational_trig_chart_keeps_the_integrand_regular_at_pi():
    f = Expression.parse("1/(cos(r)+sin(r)-1)")
    primitive = f.integrate(r)
    assert primitive.is_complete()
    assert primitive.derivative(r).substitute({r: Expression.parse("pi")}).equal_to(
        Expression.parse("-1/2")
    ).always()


def test_rational_exponentials_with_fractional_rates_use_one_coordinate():
    f = Expression.parse("1/(exp(r/2)+exp(r/3))")
    primitive = f.integrate(r)
    assert primitive.is_complete()
    assert primitive.derivative(r).substitute({r: 0}).equal_to(
        Expression.parse("1/2")
    ).always()


def test_osr_inverse_hyperbolic_move_keeps_both_real_sides():
    f = Expression.parse("artanh(tanh(2+r))^4")
    primitive = f.integrate(r, method="rubi")
    assert primitive.is_complete()
    derivative = primitive.derivative(r)
    for point in (-3, -1):
        assert derivative.substitute({r: point}).equal_to(Expression.parse("1")).always()


@pytest.mark.parametrize("endpoints, answer", [((0, 1), -1), ((1, 0), 1)])
def test_numeric_integral_encloses_the_exact_value_when_quadrature_declines(endpoints, answer):
    from verin import Integer, log

    integral = log(r).integrate(r, over=endpoints)
    assert Integer(answer).element_of(integral.numeric(digits=10).enclosure).always()


def test_exact_endpoint_comparisons_do_not_leave_numeric_conditions():
    from verin import Integer, log

    result = log(r**2).integrate(r, over=(-1, 2)).evaluate()
    assert result == 2 * log(Integer(4)) - 6


@pytest.mark.parametrize("method", ["auto", "rubi"])
def test_inverse_sine_antiderivative_has_no_hole_at_zero(method):
    from verin import arcsin

    primitive = arcsin(r).integrate(r, method=method).evaluate()
    assert primitive.substitute({r: 0}) == 1
    assert primitive.derivative(r).substitute({r: 0}) == 0


def test_pullback_antiderivative_has_no_hole_at_zero():
    from verin import Undefined, exp

    a = Symbol("a")
    primitive = (x * exp(a * x**2)).integrate(x).evaluate()
    assert primitive.substitute({x: 0, a: 2}) == Expression.parse("1/4")
    with pytest.raises(Undefined):
        primitive.substitute({x: 0, a: 0})
