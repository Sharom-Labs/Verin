"""Series expansions from Python: the generated `series_expansion` method and
the series value's questions, the required order, and the parse round trip.
The mathematics is tested in Rust (crates/calculus/tests/calculus/series)."""

import pytest

from verin import Expression, InvalidArgument, Rational, SeriesExpansion, Symbol

x = Symbol("x")


def test_series_expansion_keeps_terms_through_up_to():
    s = Expression.parse("exp(x)").series_expansion(x, up_to=3)
    assert str(s) == "1 + x + x²/2 + x³/6 + O(x⁴)"
    assert s.without_big_o() == Expression.parse("1 + x + x^2/2 + x^3/6")
    assert isinstance(s, SeriesExpansion)
    assert isinstance(s.big_o, SeriesExpansion)
    assert s.up_to == Rational(3, 1)
    assert str(s.big_o) == "O(x⁴)"
    assert s.coefficient_of(x**2) == s.coefficient_of(power=x**2) == Rational(1, 2)



def test_latex_series_shows_terms_and_error_order():
    s = Expression.parse("sin(x)").series_expansion(x, up_to=3)
    latex = s.to_latex()
    assert r"O\left(x^{4}\right)" in latex
    assert r"x - \frac{x^{3}}{6}" in latex

def test_an_expansion_without_an_order_raises():
    with pytest.raises(InvalidArgument):
        Expression.parse("sin(x)").series_expansion(x)


def test_printed_series_parse_back():
    for s in [
        Expression.parse("sin(x)").series_expansion(x, up_to=4),
        Expression.parse("log(1 + x)").series_expansion(x, up_to=2, side="left"),
        Expression.parse("sqrt(x)").series_expansion(x, up_to=1, side="right"),
        Expression.parse("1/x").series_expansion(x, at=Expression.parse("1"), up_to=2),
    ]:
        parsed = Expression.parse(str(s))
        assert isinstance(parsed, SeriesExpansion)
        assert parsed == s


def test_lazy_series_does_not_need_a_finite_stop_to_read_a_coefficient():
    from verin import infinity

    s = Expression.parse("exp(x)").series_expansion(x, up_to=infinity)
    assert isinstance(s, SeriesExpansion) and s.up_to == infinity
    for power, coefficient in [(x**5, "1/120"), (x**2, "1/2"), (x**6, "1/720")]:
        assert s.coefficient_of(power) == Expression.parse(coefficient)
    with pytest.raises(InvalidArgument, match="up_to"):
        str(s)


@pytest.mark.parametrize(
    ("source", "term"),
    [("exp(x)", "x^3/6"), ("1/(1-x)", "x^3"), ("sin(x)", "-x^7/5040")],
)
def test_general_term_specializes_to_the_coefficient_times_its_power(source, term):
    from verin import infinity

    series = Expression.parse(source).series_expansion(x, up_to=infinity)
    formula = series.general_term
    (index,) = set(formula.free_symbols()) - {x}
    assert formula.substitute({index: 3}) == Expression.parse(term)


def test_general_term_does_not_guess_from_a_finite_prefix():
    from verin import infinity

    expression = Expression.parse("tanh(x^2)")
    assert expression.series_expansion(x, up_to=infinity).general_term is None
    assert expression.series_expansion(x, up_to=2).general_term is None


@pytest.mark.parametrize("a,b", [(0, 2), (2, -1), (-3, 3)])
@pytest.mark.parametrize("cutoff", (2, 4))
def test_series_arithmetic_matches_direct_expansion_through_shared_precision(a, b, cutoff):
    left = (1 + a*x + x**2)
    right = (b + x - x**3)
    s = left.series_expansion(x, up_to=cutoff)
    t = right.series_expansion(x, up_to=cutoff + 1)
    for jet, exact in ((s + t, left + right), (s * t, left * right)):
        assert isinstance(jet, SeriesExpansion)
        assert jet == exact.series_expansion(x, up_to=cutoff)
        with pytest.raises(InvalidArgument):
            jet.coefficient_of(x**(cutoff + 1))


def test_series_multiplication_shifts_the_remainder_by_the_other_valuation():
    s = Expression.parse("x^-2 + O(x^2)")
    t = Expression.parse("x^3 + O(x^5)")
    assert s*t == Expression.parse("x + O(x^3)")
    # A remainder describes a bound, not a known zero coefficient.
    assert s.big_o * t.big_o == Expression.parse("O(x^7)")


def test_series_product_keeps_logarithmic_growth_in_the_remainder():
    s = Expression.parse("log(x) + O(x, x → 0⁺)")
    t = Expression.parse("1 + O(x, x → 0⁺)")
    assert s*t == Expression.parse("log(x) + O(x*log(x), x → 0⁺)")


def test_series_with_different_coordinates_cannot_share_coefficients():
    s = x.series_expansion(x, up_to=2)
    t = x.series_expansion(x, at=1, up_to=2)
    with pytest.raises(InvalidArgument, match="same variable, expansion point and side"):
        s + t


def test_unbounded_series_arithmetic_can_be_read_by_coefficient():
    from verin import infinity

    e = Expression.parse("exp(x)")
    s = e.series_expansion(x, up_to=infinity)
    t = (1 + x).series_expansion(x, up_to=infinity)
    assert (s + t).coefficient_of(x**2) == Rational(1, 2)
    assert (s * t).coefficient_of(x**2) == Rational(3, 2)
    assert (s * t).up_to == infinity
    assert (s + (1 + x).series_expansion(x, up_to=2)).coefficient_of(x**2) == Rational(1, 2)
