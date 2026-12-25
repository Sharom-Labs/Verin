"""The algebra operations from Python: generated methods, the `gcd` free
function, guards in results, and round trips through repr. The mathematics
is tested in Rust (crates/algebra/tests)."""

import pytest

from verin import Expression, Integer, NotPolynomial, Rational, Symbol, gcd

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


z = Symbol("z")


def test_pseudo_remainder_is_a_free_function():
    from verin import pseudo_remainder

    # 4 (x^2 + 1) = (2x - 1)(2x + 1) + 5.
    assert str(pseudo_remainder(x**2 + 1, 2 * x + 1, x)) == "5"


def test_resultant_eliminates_the_variable():
    from verin import resultant

    assert resultant(x**2 - y, x - z, x) == (z**2 - y).expand()


def test_subresultants_returns_a_list_starting_with_the_larger_degree():
    from verin import subresultants

    sequence = subresultants(x - 1, x**2 + 1, x)
    assert isinstance(sequence, list)
    assert [str(e) for e in sequence] == ["x² + 1", "x - 1", "2"]


def test_discriminant_is_a_method():
    a, b, c = Symbol("a"), Symbol("b"), Symbol("c")
    assert (a * x**2 + b * x + c).discriminant(x) == (b**2 - 4 * a * c).expand()


def test_discriminant_of_a_constant_raises():
    from verin import InvalidArgument

    with pytest.raises(InvalidArgument):
        (y + 1).discriminant(x)


def test_gcd_with_the_imaginary_unit():
    i = Expression.parse("I")
    assert gcd(x**2 + 1, x - i) == x - i


def test_degree_counts_the_given_variables():
    assert (x**2 * y + x * y**3 + z**5).degree([x, y]) == 4


def test_groebner_basis_is_a_free_function_with_keyword_options():
    from verin import groebner_basis

    x, y = Symbol("x"), Symbol("y")
    polynomials = [x * y - 2 * y, 2 * y**2 - x**2]
    assert groebner_basis(polynomials, [x, y], order="graded_reverse_lexicographic") == [
        y**3 - 2 * y,
        x**2 - 2 * y**2,
        x * y - 2 * y,
    ]
    assert groebner_basis([x**2 + 1, x + 1], [x], modulus=2) == [x + 1]


def test_reduce_and_ideal_membership_are_methods():
    from verin import is_zero_dimensional

    x, y = Symbol("x"), Symbol("y")
    ideal = [x**2 + y**2 - 1, x - y]
    assert (x**2 * y + x * y**2 + y**2).reduce([x * y - 1, y**2 - 1], [x, y]) == x + y + 1
    assert (2 * y**2 - 1).is_in_ideal(ideal, [x, y])
    assert not (y**2 - 1).is_in_ideal(ideal, [x, y])
    assert is_zero_dimensional(ideal, [x, y])


def test_ring_scope_conversion_and_evaluation():
    from verin import PolynomialRing, Rationals, Indeterminate, InvalidArgument, Ring, Field
    ring, t = PolynomialRing("t", coefficient_domain=Rationals)
    ordinary, s = Symbol("t"), Symbol("ring_source")
    assert isinstance(Rationals, Field) and isinstance(ring, Ring)
    assert isinstance(t, Indeterminate) and t.ring is ring and t != ordinary
    p = ring((ordinary + 1)**2)
    assert p == ring((s + 1)**2, variables=s) == (t + 1)**2
    assert p.degree(variables=t) == 2 and p(3) == Integer(16)
    assert p.expand() == p and p.coefficient_of(t) == Integer(2)
    assert p/ring(2) == p*Rational(1,2)
    assert (p-p).expand().equal_to(0).always() is True
    assert (p-p).ring == ring and (p-p)(4) == Integer(0)
    assert eval(repr(p)) == p
    with pytest.raises(InvalidArgument):
        ring(ordinary+s, variables={s:t})
    with pytest.raises(InvalidArgument):
        ring(s)
    with pytest.raises(InvalidArgument):
        ring(ordinary/ordinary)


def test_no_implicit_ring_extension():
    from verin import PolynomialRing, Rationals, Integers, InvalidArgument, FiniteField
    _, a = PolynomialRing("a", coefficient_domain=Integers)
    _, b = PolynomialRing("a", coefficient_domain=Rationals)
    with pytest.raises(InvalidArgument):
        a + b
    with pytest.raises(InvalidArgument):
        a + Rational(1, 2)
    assert (b + Rational(1, 2))(2) == Rational(5, 2)
    _, u = PolynomialRing("u", coefficient_domain=FiniteField(9))
    assert (u+1)**3 == u**3 + 1
    with pytest.raises(InvalidArgument):
        FiniteField(6)


def test_expansion_queries_use_the_compact_polynomial():
    x = Symbol("compact_x")
    p = ((1 + x)**1000).expand()
    assert p.is_deferred
    assert p.degree(variables=x) == 1000
    assert p.coefficient_of(x**2) == Integer(499500)
    assert p.substitute({x: 0}) == Integer(1)
    assert p.equal_to(0).always() is False
    small = ((x+1)**2).expand()
    expected = x**2 + 2*x + 1
    assert str(small) == str(expected)
    assert hash(small) == hash(expected)
    assert small == expected == small.evaluate()
    assert small + 1 == expected + 1
    assert expected.coefficient_of(x**2) == Integer(1)
    assert ((x+1)**2 - expected).expand().equal_to(0).always() is True


def test_several_ring_variables_are_ordered_and_evaluated_by_key():
    from collections import UserDict
    from verin import InvalidArgument, PolynomialRing, Rationals

    ring, y, x = PolynomialRing("y", "x", coefficient_domain=Rationals)
    assert (ring, y, x) == PolynomialRing(("y", "x"), coefficient_domain=Rationals)
    p = y**2 + 3*x
    assert p(UserDict({x: 2, y: 5})) == Integer(31)
    partial = p({y: 5})
    assert partial.ring == ring
    assert eval(repr(partial))({x: 2}) == p({x: 2, y: 5})
    assert eval(repr(p)) == p
    for wrong_key in (Symbol("x"), "x", object()):
        with pytest.raises(InvalidArgument, match="y, x"):
            p({wrong_key: 2})
    with pytest.raises(InvalidArgument, match="mapping"):
        p(2)
    with pytest.raises(TypeError, match="mapping"):
        p(2, 5)
    with pytest.raises(InvalidArgument, match="whitespace"):
        PolynomialRing("x y", coefficient_domain=Rationals)


@pytest.mark.parametrize("a,b,u,v", [(2, 3, 4, -1), (0, -1, 2, 0), (-3, 1, -2, 4)])
def test_ring_arithmetic_commutes_with_conversion_and_evaluation(a, b, u, v):
    from verin import PolynomialRing, Rationals

    s, t = Symbol("a"), Symbol("b")
    ring, x, y = PolynomialRing("x", "y", coefficient_domain=Rationals)
    mapping = {s: x, t: y}
    f, g = s**2 + a*t, b*s + 1
    expression = f*g + g**2
    p = ring(f, variables=mapping)*ring(g, variables=mapping) + ring(g, variables=mapping)**2
    assert p == ring(expression, variables=mapping)
    assert p({x: u, y: v}) == expression.substitute({s: u, t: v})
    assert p({x: u})({y: v}) == p({y: v})({x: u}) == p({x: u, y: v})


@pytest.mark.parametrize("alternate", [False, True])
def test_ring_conversion_rejects_a_guard_on_the_polynomial_generator(alternate):
    from verin import InvalidArgument, PolynomialRing, Rationals

    ring, x, y = PolynomialRing("x", "y", coefficient_domain=Rationals)
    s = Symbol("ring_guard_source")
    # Check both a previously converted expression and one whose source
    # variable is bound by the explicit conversion mapping.
    if alternate:
        value = (s + 1).assume(s.not_equal_to(0))
        with pytest.raises(InvalidArgument, match="conditions on the polynomial variable"):
            ring(value, variables={s: y})
    else:
        value = (x + y).assume((x + 1).not_equal_to(0))
        with pytest.raises(InvalidArgument, match="conditions on the polynomial variable"):
            ring(value)
    # A separate parameter guard is legal and must survive conversion.
    guard = s.not_equal_to(0)
    assert ring((x + y).assume(guard)) == (x + y).assume(guard)



def test_ring_evaluation_cannot_leave_a_guard_on_an_evaluated_coordinate():
    from verin import InvalidArgument, PolynomialRing, Rationals

    ring, x, y = PolynomialRing("x", "y", coefficient_domain=Rationals)
    p = (x + y).assume(x.not_equal_to(0))
    partial = p({y: 4})
    assert partial.ring == ring
    assert partial.equal_to(x + 4).always() is True
    with pytest.raises(InvalidArgument, match="conditions on the polynomial variable"):
        partial({x: 0})

    external = Symbol("x").not_equal_to(0)
    assert (x + y).assume(external)({x: 0, y: 4}) == Integer(4).assume(external)


@pytest.mark.parametrize("coefficient", [
    "sqrt(5+2*sqrt(6))-sqrt(2)-sqrt(3)",
    "sin(degree_phase)^2+cos(degree_phase)^2-1",
    "(sqrt(9+4*sqrt(5))-(2+sqrt(5)))^6",
    "(log(35)-log(5)-log(7))^5",
])
def test_degree_ignores_provably_zero_leading_coefficients(coefficient):
    x = Symbol("degree_variable")
    c = Expression.parse(coefficient)
    for exponent in (2, 5):
        assert (c * x**exponent + x).degree(x) == 1


def test_gcd_discards_a_power_of_a_closed_zero_coefficient():
    x = Symbol("gcd_closed_zero_coefficient")
    zero = Expression.parse("sqrt(9+4*sqrt(5))-(2+sqrt(5))")
    from verin import gcd

    assert gcd(zero**4 * x**3 + x, x**2) == x
