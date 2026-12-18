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
    assert str((1 / r).integrate(r)) == "log(|r|)"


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


def test_transcendental_method():
    e = Expression.parse("x * exp(x)")
    assert e.integrate(x, method="risch") == Expression.parse("(x - 1)*exp(x)")
    assert not e.integrate(x, method="hermite").is_complete()
    assert not Expression.parse("exp(-x**2)").integrate(x, method="risch").is_complete()
