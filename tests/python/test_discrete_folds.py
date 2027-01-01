"""Discrete range and set operations use the same bound value in every format."""

import pytest

from verin import Expression, Integer, InvalidArgument, Rationals, Reals, Symbol


@pytest.mark.parametrize(("a", "b"), [(-4, -2), (-3, 3), (0, 0), (2, 4), (2, 1)])
def test_finite_range_agrees_with_explicit_folds(a, b):
    k = Symbol("fold_index")
    f = 2 * k**2 - k + 1
    assert f.sum(k, (a, b)) == Integer(sum(2 * i**2 - i + 1 for i in range(a, b + 1)))
    expected = 1
    for i in range(a, b + 1):
        expected *= 2 * i**2 - i + 1
    assert f.product(k, (a, b)) == Integer(expected)


@pytest.mark.parametrize("operation", ["sum", "product"])
def test_bound_terms_are_alpha_equivalent_and_do_not_capture(operation):
    k, j, n, x = (Symbol(name) for name in ("fold_k", "fold_j", "fold_n", "fold_x"))
    a = getattr(Expression.parse("sin(fold_k + fold_x)"), operation)(k, (1, n))
    b = getattr(Expression.parse("sin(fold_j + fold_x)"), operation)(j, (1, n))
    assert a == b
    assert set(a.free_symbols()) == {n, x}
    substituted = a.substitute({x: k})
    assert set(substituted.free_symbols()) == {n, k}
    assert substituted == getattr(Expression.parse("sin(fold_j + fold_k)"), operation)(j, (1, n))
    assert Expression.parse(str(a)) == a
    assert ("∑" if operation == "sum" else "∏") in a.to_text("pretty")
    assert (r"\sum" if operation == "sum" else r"\prod") in a.to_latex()
    assert not a.is_complete()


def test_finite_sets_drop_duplicates_and_can_bind_tuples():
    k, j = Symbol("set_fold_k"), Symbol("set_fold_j")
    points = Expression.parse("FiniteSet((2, 3), (5, 1), (2, 3))")
    assert (k * j).sum((k, j), points) == Integer(11)
    assert (k + j).product((k, j), points) == Integer(30)
    with pytest.raises(InvalidArgument, match="countable"):
        k.sum(k, Reals)
    assert not k.sum(k, Rationals).is_complete()


@pytest.mark.parametrize("n", [-2, 0, 1, 3, 8, 17])
def test_closed_forms_agree_with_explicit_folds_at_symbolic_endpoints(n):
    from fractions import Fraction
    from math import prod

    from verin import Integers, Naturals, Rational

    k, upper = Symbol("form_k"), Symbol("form_upper", domain=Integers)
    polynomial = Expression.parse("(2*form_k - 3)^5 + 4*form_k^2 - 2")
    geometric = Expression.parse("3*(1/2)^(2*form_k-1)")
    telescoping = Expression.parse("(2*form_k+3)/(form_k*(form_k+1)*(form_k+2))")
    product = Expression.parse("(2*form_k+2)/(3*form_k+9)")
    # Upper is kept symbolic during method selection, so none of these
    # calls can mistakenly test the finite enumerator instead.
    cases = [
        (polynomial.sum(k, (1, upper)), sum((2*i-3)**5 + 4*i*i - 2 for i in range(1, n+1))),
        (geometric.sum(k, (1, upper)), sum(3*Fraction(1, 2)**(2*i-1) for i in range(1, n+1))),
        (telescoping.sum(k, (1, upper)), sum(Fraction(2*i+3, i*(i+1)*(i+2)) for i in range(1, n+1))),
        (product.product(k, (1, upper)), prod(Fraction(2*i+2, 3*i+9) for i in range(1, n+1))),
    ]
    for formula, answer in cases:
        assert formula.is_complete()
        expected = Fraction(answer)
        assert formula.substitute({upper: Integer(n)}) == Rational(expected.numerator, expected.denominator)
    assert (Integer(1) / (k * (k + 1))).sum(k, Naturals).is_complete() is False


def test_geometric_tail_directions_and_proved_oscillation():
    from verin import Integers, Naturals, NoLimit, infinity

    k = Symbol("geometric_k")
    assert Expression.parse("(1/2)^geometric_k").sum(k, Naturals) == Integer(2)
    assert Expression.parse("2^geometric_k").sum(k, (-infinity, -2)) == Expression.parse("1/2")
    assert Expression.parse("2^geometric_k").sum(k, Integers) == infinity
    assert Expression.parse("(1/2)^abs(geometric_k)").sum(k, Integers) == Integer(3)
    assert not k.sum(k, Integers).is_complete()
    oscillating = Expression.parse("(-1)^geometric_k").sum(k, Naturals).evaluate()
    assert isinstance(oscillating, NoLimit) and oscillating.is_complete()
    assert oscillating.bounds == [Integer(0), Integer(1)]
    product = Integer(-1).product(k, Naturals)
    assert isinstance(product, NoLimit) and product.is_complete()
    assert product.bounds == [Integer(-1), Integer(1)]
    assert Expression.parse("(1/2)^geometric_k").product(k, Naturals) == Integer(0)


@pytest.mark.parametrize(("ratio", "start", "side", "bits"), [
    ((1, 2), 0, "right", 25),
    ((-2, 3), 2, "right", 53),
    ((7, 8), 1, "right", 24),
    ((-1, 3), -2, "left", 40),
    ((2, 5), 0, "both", 65),
])
def test_numeric_sum_encloses_a_prefix_with_its_independent_tail_bound(ratio, start, side, bits):
    from fractions import Fraction

    from verin import Integers, Rational, infinity

    k = Symbol("numeric_index")
    q = Fraction(*ratio)
    base = Rational(*ratio)
    n = 256 if q == Fraction(7, 8) else 192
    if side == "right":
        pending = (base**k).sum(k, (start, infinity))
        first = q**start
    elif side == "left":
        pending = ((Rational(ratio[1], ratio[0]))**k).sum(k, (-infinity, start))
        first = q**(-start)
    else:
        pending = Expression.parse("(2/5)^abs(numeric_index)").sum(k, Integers)
        # Include index zero only once.
        first = 1 + q
    # Independent, term-by-term exact partial sum and a majorant for all
    # omitted terms; the implementation uses ball arithmetic and blocks.
    term, prefix = first, Fraction(0)
    for _ in range(n):
        prefix += term
        term *= q
    error = abs(term) / (1 - abs(q))
    assert pending.is_deferred
    approximation = pending.numeric(bits=bits)
    assert pending.is_deferred
    enclosure = approximation.enclosure
    for point in (prefix - error, prefix + error):
        assert Rational(point.numerator, point.denominator).element_of(enclosure).always()
    far = prefix * (1 + Fraction(1, 2 ** (bits - 2)))
    assert not Rational(far.numerator, far.denominator).element_of(enclosure).sometimes()


def test_numeric_sum_uses_finite_terms_and_preserves_its_scoped_source():
    from verin import Interval, PrecisionNotReached

    k = Symbol("numeric_finite_index")
    pending = (2 * k**2 - k + 1).sum(k, (-3, 3))
    result = pending.numeric(digits=12)
    assert result.enclosure == Interval(63, 63)
    assert pending.is_deferred
    assert eval(repr(result), {"Expression": Expression}) == result
    unsupported = k.sum(k, Rationals)
    with pytest.raises(PrecisionNotReached):
        unsupported.numeric(bits=12)
    assert unsupported.is_deferred


def test_numeric_sum_encloses_multiple_contracting_progressions():
    from verin import Naturals, Rational

    k = Symbol("mixed_numeric_index")
    pending = (Rational(3, 5)**k - 2 * Rational(-1, 4)**k).sum(k, Naturals)
    result = pending.numeric(bits=30)
    assert Rational(9, 10).element_of(result.enclosure).always()
    assert pending.is_deferred


def test_bound_names_are_round_trip_presentation_only():
    from verin import Naturals, NoLimit, infinity

    k, j = Symbol("shownK"), Symbol("shownJ")
    a, b = (1 / (1 + k**k)).sum(k, (1, infinity)), (1 / (1 + j**j)).sum(j, (1, infinity))
    assert a == b and hash(a) == hash(b)
    for variable, value in (("shownK", a), ("shownJ", b)):
        assert variable in str(value) and "#1" not in str(value)
        assert variable in repr(value) and eval(repr(value), {"Expression": Expression}) == value
        assert variable in value.to_latex() and r"\#1" not in value.to_latex()
        assert variable in value.to_text("pretty") and value.free_symbols() == []
    divergent = ((-1)**k).sum(k, Naturals).evaluate()
    assert isinstance(divergent, NoLimit)
    assert "shownK" in str(divergent) and "#1" not in str(divergent)
    assert eval(repr(divergent), {"Expression": Expression}) == divergent
    assert divergent.bounds == [Integer(0), Integer(1)]


def test_inverse_power_numeric_tail_and_harmonic_divergence():
    from verin import exact, infinity

    k = Symbol("inverse_power_index")
    series = (1 / k**2).sum(k, (1, infinity))
    enclosure = series.numeric(digits=20).enclosure
    assert series.is_deferred
    # 40-digit rational reference from π²/6, well inside the requested ball.
    value = exact("1.644934066848226436472415166646025189219")
    assert value.element_of(enclosure).always()
    assert not exact("1.64493406684822643646").element_of(enclosure).sometimes()
    assert (1 / k).sum(k, (1, infinity)) == infinity


def test_small_symbolic_closed_forms_are_normalized():
    from verin import Integers

    k = Symbol("normalize_index")
    n = Symbol("normalizeN", domain=Integers)
    squares = (k**2).sum(k, (1, n)).substitute({n: n + 1})
    # A concrete check protects definedness and the factor shape is examined
    # with the normal form users see. The empty-range case remains explicit.
    assert squares.substitute({n: Integer(3)}) == Integer(30)
    square_text = str((k**2).sum(k, (1, n)))
    assert "(normalizeN + 1)" in square_text and "(2·normalizeN + 1)" in square_text
    telescope_text = str((1 / (k * (k + 1))).sum(k, (1, n)))
    assert "normalizeN/(normalizeN + 1)" in telescope_text


@pytest.mark.parametrize(("body", "start", "expected"), [
    ("1/n^6", 1, "pi^6/945"),
    ("n^3/3^n", 1, "33/8"),
    ("(-1)^(n+1)/n", 1, "log(2)"),
    ("1/(n*(n+1)*(n+2))", 1, "1/4"),
    ("(-1)^n/(2*n+1)", 0, "pi/4"),
    ("1/(4*n^2-1)", 1, "1/2"),
    ("1/(n^2*(n+1))", 1, "pi^2/6-1"),
    ("(-1)^n/(2*n+5)", 0, "pi/4-2/3"),
])
def test_infinite_sums_return_exact_values(body, start, expected):
    from verin import infinity

    n = Symbol("n")
    answer = Expression.parse(body).sum(n, (start, infinity)).evaluate()
    assert answer == Expression.parse(expected)


def test_partial_fraction_sums_check_convergence_and_original_poles():
    from verin import infinity

    n = Symbol("n")
    assert (1 / n - 1 / (2 * n + 1)).sum(n, (1, infinity)).evaluate() == infinity
    assert (1 / (2 * n + 1) - 1 / n).sum(n, (1, infinity)).evaluate() == -infinity
    rational_pole = (1 / (n**2 - 4)).sum(n, (1, infinity)).evaluate()
    assert not rational_pole.is_complete()


def test_symbolic_geometric_moment_keeps_its_convergence_condition():
    from verin import Rational, Undefined, infinity

    n = Symbol("n")
    r = Symbol("r", domain=Reals)
    answer = (n * r**n).sum(n, (1, infinity)).evaluate()
    assert answer.substitute({r: Rational(-1, 2)}) == Rational(-2, 9)
    assert answer.substitute({r: Integer(0)}) == Integer(0)
    with pytest.raises(Undefined):
        answer.substitute({r: Integer(2)})


def test_noncontracting_polynomial_geometric_sums_report_their_outcomes():
    from verin import NoLimit, infinity

    n = Symbol("n")
    over = (1, infinity)
    assert (-n * 2**n).sum(n, over).evaluate() == -infinity
    result = (n * (-1)**n).sum(n, over).evaluate()
    assert isinstance(result, NoLimit)
    assert result.bounds == [-infinity, infinity]


def test_infinite_rational_product_checks_scale_decay_and_denominator_poles():
    from verin import NoLimit, infinity

    n = Symbol("n")
    over = (1, infinity)
    factor = (n + 1)**2 / (n * (n + 2))
    assert factor.product(n, over) == Integer(2)
    assert (n / (n + 2)).product(n, over) == Integer(0)
    assert ((n + 2) / n).product(n, over) == infinity
    oscillation = (-factor).product(n, over)
    assert isinstance(oscillation, NoLimit)
    assert oscillation.bounds == [Integer(-2), Integer(2)]
    # A zero at index 2 does not license a value when index 3 is undefined.
    assert not ((n - 2) / (n - 3)).product(n, over).is_complete()


def test_gosper_certifies_symbolic_finite_factorial_sum():
    from math import factorial

    from verin import Naturals, settings

    k = Symbol("gosper_k")
    n = Symbol("gosper_n", domain=Naturals)
    term = Expression.parse("gosper_k*factorial(gosper_k)")
    with settings(recording=True) as cfg:
        answer = term.sum(k, (0, n)).evaluate()
        certificate, level = cfg.recording.certify(answer)
    assert certificate.kind == "gosper_sum"
    assert level == "inconclusive"
    assert answer.substitute({n: 7}).evaluate() == Integer(sum(j * factorial(j) for j in range(8)))


def test_gosper_certifies_infinite_factorial_telescope():
    from verin import Rational, infinity, settings

    k = Symbol("gosper_k")
    term = Expression.parse("gosper_k/factorial(gosper_k+1)")
    with settings(recording=True) as cfg:
        answer = term.sum(k, (4, infinity)).evaluate()
        certificate, level = cfg.recording.certify(answer)
    assert answer == Rational(1, 24)
    assert certificate.kind == "gosper_sum" and level == "inconclusive"


@pytest.mark.parametrize(("shift", "extra"), [(0, 0), (2, 3)])
def test_binomial_convolution_has_a_replayable_wz_certificate(shift, extra):
    from math import comb

    from verin import Naturals, settings

    n = Symbol("wz_top", domain=Naturals)
    k = Symbol("wz_k")
    term = Expression.parse(
        f"factorial(wz_n)*factorial(wz_n+{extra})/"
        f"(factorial(wz_k)*factorial(wz_n-wz_k)*"
        f"factorial(wz_k+{shift})*factorial(wz_n+{extra}-{shift}-wz_k))"
    )
    term = term.substitute({Symbol("wz_n"): n})
    with settings(recording=True) as cfg:
        answer = term.sum(k, (0, n)).evaluate()
        certificate, level = cfg.recording.certify(answer)
    assert certificate.kind == "wz_sum" and level == "inconclusive"
    expected = sum(comb(7, j) * comb(7 + extra, j + shift) for j in range(8))
    assert answer.substitute({n: 7}).evaluate() == Integer(expected)


@pytest.mark.parametrize(("body", "lo", "value"), [
    ("1/factorial(power_k)", 0, "exp(1)"),
    ("(1/3)^(2*power_k+1)/factorial(2*power_k+1)", 0, "sinh(1/3)"),
    ("(-1/3)^power_k/power_k", 1, "-log(4/3)"),
    ("(-1)^power_k/power_k", 1, "-log(2)"),
    ("I^power_k/power_k", 1, "-log(1-I)"),
])
def test_infinite_sum_inverts_complete_power_series(body, lo, value):
    from verin import infinity

    k = Symbol("power_k")
    assert Expression.parse(body).sum(k, (lo, infinity)).evaluate() == Expression.parse(value)


def test_odd_factorial_series_accepts_a_symbolic_parameter():
    from verin import infinity

    k = Symbol("odd_series_k")
    x = Symbol("odd_series_real", domain=Reals)
    term = Expression.parse("odd_series_x^(2*odd_series_k+1)/factorial(2*odd_series_k+1)")
    term = term.substitute({Symbol("odd_series_x"): x})
    assert term.sum(k, (0, infinity)).evaluate() == Expression.parse(
        "sinh(odd_series_x)"
    ).substitute({Symbol("odd_series_x"): x})


def test_log_power_series_parameter_boundary_is_not_discarded():
    from verin import Undefined, infinity

    k, x = Symbol("log_k"), Symbol("log_x", domain=Reals)
    answer = (x**k / k).sum(k, (1, infinity)).evaluate()
    assert answer.substitute({x: -1}).evaluate() == Expression.parse("-log(2)")
    for outside in (1, 2, -2):
        with pytest.raises(Undefined):
            answer.substitute({x: outside}).evaluate()
    assert (1 / k).sum(k, (1, infinity)).evaluate() == infinity
    assert (2**k / k).sum(k, (1, infinity)).evaluate() == infinity
    oscillation = ((-2)**k / k).sum(k, (1, infinity)).evaluate()
    assert oscillation.bounds == [-infinity, infinity]


@pytest.mark.parametrize(("factor", "first", "value"), [
    ("1-1/product_k^2", 2, "1/2"),
    ("4*product_k^2/(4*product_k^2-1)", 1, "pi/2"),
])
def test_rational_products_use_the_exact_limit_of_partial_products(factor, first, value):
    from verin import infinity

    k = Symbol("product_k")
    assert Expression.parse(factor).product(k, (first, infinity)) == Expression.parse(value)


@pytest.mark.parametrize(("summand", "top", "alternate"), [
    ("2^ct_k*factorial(ct_n)/(factorial(ct_k)*factorial(ct_n-ct_k))", 1, False),
    ("(-1)^ct_k*(factorial(2*ct_n)/(factorial(ct_k)*factorial(2*ct_n-ct_k)))^3", 2, True),
])
def test_creative_telescoping_certifies_closed_factorial_sums(summand, top, alternate):
    from math import comb

    from verin import Naturals, settings

    k = Symbol("ct_k")
    n = Symbol("ct_natural", domain=Naturals)
    term = Expression.parse(summand).substitute({Symbol("ct_n"): n})
    with settings(recording=True) as cfg:
        answer = term.sum(k, (0, top * n)).evaluate()
        cert, level = cfg.recording.certify(answer)
    assert cert.kind == "creative_telescoping" and level == "inconclusive"
    for j in (0, 1, 3):
        prefix = sum(
            (-1)**i * comb(top*j, i)**3 if alternate else 2**i * comb(j, i)
            for i in range(top*j + 1)
        )
        assert answer.substitute({n: j}).evaluate() == Integer(prefix)


def test_creative_telescoping_records_a_recurrence_without_claiming_a_closed_form():
    from math import comb

    from verin import Naturals, settings

    k = Symbol("order_two_k")
    n = Symbol("order_two_natural", domain=Naturals)
    term = Expression.parse(
        "2^order_two_k*(factorial(order_two_n)/(factorial(order_two_k)*"
        "factorial(order_two_n-order_two_k)))^2"
    ).substitute({Symbol("order_two_n"): n})
    with settings(recording=True) as cfg:
        answer = term.sum(k, (0, n)).evaluate()
        certificate, level = cfg.recording.certify(answer)
    assert not answer.is_complete()
    assert certificate.kind == "creative_telescoping" and level == "inconclusive"
    coefficients = certificate.payload[3].arguments

    def direct(m):
        return sum(2**i * comb(m, i)**2 for i in range(m + 1))

    for j in (0, 1, 4):
        values = [c.substitute({n: j}).evaluate() for c in coefficients]
        assert sum(c * direct(j + i) for i, c in enumerate(values)) == Integer(0)


def test_gamma_ratio_closure_checks_a_singular_initial_step_separately():
    from verin import Naturals, settings

    n = Symbol('singular_telescoper_n', domain=Naturals)
    k = Symbol('singular_telescoper_k')
    summand = Expression.parse(
        'singular_telescoper_m*2^singular_telescoper_k*factorial(singular_telescoper_m)/'
        '(factorial(singular_telescoper_k)*factorial(singular_telescoper_m-singular_telescoper_k))'
    ).substitute({Symbol('singular_telescoper_m'): n})
    with settings(recording=True) as cfg:
        answer = summand.sum(k, (0, n)).evaluate()
        certificate, evidence = cfg.recording.certify(answer)
    assert certificate.kind == 'creative_telescoping' and evidence == 'inconclusive'
    leading = certificate.payload[3].arguments[-1]
    assert leading.substitute({n: 0}).evaluate() == Integer(0)
    # Although S(0) = 0, S(1) = 3. The recurrence cannot propagate the
    # initial zero across its singular first step.
    assert answer.is_complete()
    for j, expected in [(0, 0), (1, 3), (4, 324)]:
        assert answer.substitute({n: j}).evaluate() == Integer(expected)


def _certified_telescoping_sum(term, n, k):
    from verin import settings

    with settings(recording=True) as cfg:
        answer = term.sum(k, (0, n)).evaluate()
        certificate, evidence = cfg.recording.certify(answer)
    assert answer.is_complete()
    assert certificate.kind == "creative_telescoping" and evidence == "inconclusive"
    return answer


def test_binomial_theorem_certifies_two_symbolic_weights_including_zero_specializations():
    from math import comb

    from verin import Naturals

    n = Symbol("weighted_binomial_n", domain=Naturals)
    k, x, y = map(Symbol, ("weighted_k", "binomial_x", "binomial_y"))
    term = Expression.parse(
        "factorial(weighted_n)*binomial_x^weighted_k*binomial_y^(weighted_n-weighted_k)/"
        "(factorial(weighted_k)*factorial(weighted_n-weighted_k))"
    ).substitute({Symbol("weighted_n"): n})
    answer = _certified_telescoping_sum(term, n, k)
    for j, a, b in ((0, 0, 0), (3, 0, 2), (5, 3, 0), (3, 2, -2), (6, -2, 3)):
        expected = sum(comb(j, i) * a**i * b**(j-i) for i in range(j+1))
        assert answer.substitute({n: j, x: a, y: b}).evaluate() == Integer(expected)


@pytest.mark.parametrize("zero_extended", [False, True])
def test_vandermonde_certifies_three_independent_indices_on_its_domain(zero_extended):
    from math import comb

    from verin import Naturals, Piecewise, Undefined

    n, m, r = (Symbol(f"vandermonde_{key}", domain=Naturals) for key in "nmr")
    k = Symbol("vandermonde_k")
    term = Expression.parse(
        "factorial(v_n)*factorial(v_m)/(factorial(vandermonde_k)*"
        "factorial(v_n-vandermonde_k)*factorial(v_r-vandermonde_k)*"
        "factorial(v_m-v_r+vandermonde_k))"
    ).substitute({Symbol(f"v_{key}"): value for key, value in zip("nmr", (n, m, r))})
    cases = [(0, 4, 2), (2, 5, 4), (3, 3, 3), (2, 4, 2)]
    if zero_extended:
        term = Piecewise((term, (r - k >= 0) & (r - k <= m)), otherwise=0)
        # At n=1 the recurrence has zero leading coefficient for m=2, r=4.
        cases += [(j, 2, 4) for j in range(5)]
    answer = _certified_telescoping_sum(term, n, k)
    for N, M, R in cases:
        expected = sum(
            comb(N, j) * comb(M, R-j) for j in range(N+1) if 0 <= R-j <= M
        )
        assert answer.substitute({n: N, m: M, r: R}).evaluate() == Integer(expected)
    if not zero_extended:
        # The raw factorial quotient is undefined when its support is exceeded.
        with pytest.raises(Undefined):
            answer.substitute({n: 3, m: 3, r: 2}).evaluate()


def test_saalschuetz_certifies_a_balanced_gamma_sum_with_independent_parameters():
    from fractions import Fraction
    from math import comb, factorial

    from verin import Naturals, PositiveReals, Rational

    n = Symbol("saalschuetz_n", domain=Naturals)
    a, b, h = (Symbol(f"saal_{name}", domain=PositiveReals) for name in "abh")
    k = Symbol("saal_k")
    term = Expression.parse(
        "factorial(saal_n)*gamma(s_a+saal_k)*gamma(s_b+saal_k)*"
        "gamma(s_h+saal_n-saal_k)*gamma(s_a+s_b+s_h)/"
        "(factorial(saal_k)*factorial(saal_n-saal_k)*gamma(s_a)*gamma(s_b)*"
        "gamma(s_h+saal_n)*gamma(s_a+s_b+s_h+saal_k))"
    ).substitute({Symbol("saal_n"): n, Symbol("s_a"): a, Symbol("s_b"): b, Symbol("s_h"): h})
    answer = _certified_telescoping_sum(term, n, k)

    def gamma(i):
        return factorial(i - 1)

    for N, A, B, H in ((0, 1, 2, 3), (1, 1, 2, 3), (3, 2, 1, 1), (4, 2, 3, 4)):
        C = A + B + H
        expected = sum(
            Fraction(
                comb(N, j) * gamma(A+j) * gamma(B+j) * gamma(H+N-j) * gamma(C),
                gamma(A) * gamma(B) * gamma(H+N) * gamma(C+j),
            )
            for j in range(N+1)
        )
        actual = answer.substitute({n: N, a: A, b: B, h: H}).evaluate()
        assert actual == Rational(expected.numerator, expected.denominator)


@pytest.mark.parametrize("operation,glyph,command", [("sum", "∑", r"\sum"), ("product", "∏", r"\prod")])
def test_pretty_and_latex_print_inclusive_bounds(operation, glyph, command):
    from verin import Symbol

    x, k, n = map(Symbol, ("x", "k", "n"))
    fold = getattr(x**k, operation)(k, (1, n))
    pretty = fold.to_text("pretty")
    assert "k = 1" in pretty and "n" in pretty and glyph in pretty
    assert command + "_{k=1}^{n}" in fold.to_latex()
    assert r"\in" not in fold.to_latex()


@pytest.mark.parametrize(("operation", "operator"), [("sum", "sum"), ("product", "prod")])
def test_inclusive_folds_display_the_index_and_both_endpoints(operation, operator):
    k, n, x = (Symbol(name) for name in ("k", "n", "x"))
    fold = getattr(x**k, operation)(k, (1, n))
    first, *_, last = fold.to_text("pretty").splitlines()
    assert "n" in first and "k = 1" in last
    assert rf"\{operator}_{{k=1}}^{{n}}" in fold.to_latex()


def test_a_power_series_from_zero_includes_a_zero_base():
    from verin import Undefined, infinity

    k, x = Symbol("zero_base_k"), Symbol("zero_base_x", domain=Reals)
    for term in (x**k, (k + 1) * x**k):
        answer = term.sum(k, (0, infinity)).evaluate()
        assert answer.substitute({x: 0}).evaluate() == 1
    answer = (x**k).sum(k, (-1, infinity)).evaluate()
    with pytest.raises(Undefined):
        answer.substitute({x: 0}).evaluate()
