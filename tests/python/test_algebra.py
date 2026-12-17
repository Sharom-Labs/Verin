"""The algebra operations from Python: generated methods, the `gcd` free
function, guards in results, and round trips through repr. The mathematics
is tested in Rust (crates/algebra/tests)."""

import pytest

from cedar import Expression, Integer, NotPolynomial, Rational, Symbol, gcd

x = Symbol("x")
y = Symbol("y")


def test_expand_multiplies_out_powers_of_sums():
    assert str(((x + 1) ** 3).expand()) == "x³ + 3·x² + 3·x + 1"


def test_factor_gives_irreducible_factors():
    assert str((x**2 - 1).factor()) == "(x - 1)·(x + 1)"


def test_factor_splits_polynomials_in_several_variables():
    assert str((x**2 - y**2).factor()) == "(x + y)·(x - y)"


def test_gcd_of_polynomials_in_several_variables():
    assert str(gcd(x**2 - y**2, x**2 + 2 * x * y + y**2)) == "x + y"


def test_cancel_keeps_a_guard_for_the_cancelled_factor():
    assert str(((x**2 - 1) / (x - 1)).cancel()) == "x + 1  (x ≠ 1)"


def test_together_puts_terms_over_a_common_denominator():
    assert str((1 / x + 1 / y).together()) == "(x + y)/(x·y)"


def test_gcd_is_a_free_function():
    assert str(gcd(x**2 - 1, x**2 + 2 * x + 1)) == "x + 1"
    assert str(gcd(2 * x + 2, 4 * x + 4)) == "2·x + 2"


def test_gcd_of_a_rational_function_raises_not_polynomial():
    with pytest.raises(NotPolynomial):
        gcd(1 / (x + 1), x)


@pytest.mark.parametrize(
    "result",
    [
        ((x + y + 1) ** 2).expand(),
        (2 * x**2 - 2).factor(),
        (x**2 - y**2).factor(),
        ((x**2 - 1) / (x - 1)).cancel(),
        (x / 2 + Rational(1, 3)).together(),
        gcd(x**2 * y + x * y, x * y**2 + y**2),
    ],
    ids=str,
)
def test_results_round_trip_through_repr(result):
    names = {"x": x, "y": y, "Integer": Integer, "Rational": Rational}
    assert eval(repr(result), names) == result
    assert isinstance(result, Expression)
