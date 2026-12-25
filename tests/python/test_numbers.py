import pytest

from verin import Rational, exact


def test_exact_decimal_is_a_rational_not_a_rounded_float():
    assert exact("0.1000000000000000000001") == Rational(
        1000000000000000000001, 10000000000000000000000
    )


@pytest.mark.parametrize("text", ["1 + 2", "-.", "1.2.3", "1e", "1e+", "1e2e3", "nan"])
def test_exact_rejects_text_that_is_not_one_literal(text):
    with pytest.raises(ValueError, match="decimal literal"):
        exact(text)


@pytest.mark.parametrize("mode,rounded", [
    ("nearest", Rational(5, 16)),
    ("toward_zero", Rational(5, 16)),
    ("toward_positive_infinity", Rational(3, 8)),
    ("toward_negative_infinity", Rational(5, 16)),
])
def test_rounding_changes_float_but_not_an_enclosure(mode, rounded):
    from verin import Approximation, Float, Interval, settings

    value = Rational(1, 3)
    with settings(rounding=mode):
        assert Float(value, bits=3) == Float(rounded, bits=3)
        result = value.numeric(bits=3)
    assert isinstance(result, Approximation)
    assert result.enclosure == Interval(value, value)


@pytest.mark.parametrize(("mode", "boundary", "below", "above"), [
    ("nearest", 514, 512, 516),
    ("nearest", -514, -516, -512),
    ("toward_zero", -512, -512, -510),
    ("toward_positive_infinity", 512, 512, 516),
    ("toward_negative_infinity", 512, 510, 512),
])
def test_float_refines_a_root_near_a_binary_rounding_boundary(mode, boundary, below, above):
    from fractions import Fraction
    from verin import Expression, Float, settings

    # The boundary is exact, but neither result is: a too-wide first box
    # cannot tell which side of the boundary contains the root.
    with settings(rounding=mode):
        for side, expected in [(-1, below), (1, above)]:
            square = Fraction(boundary, 256)**2 + Fraction(
                side if boundary > 0 else -side, 1 << 20,
            )
            sign = "-" if boundary < 0 else ""
            source = Expression.parse(f"{sign}sqrt({square})")
            assert Float(source, bits=8) == Float(Rational(expected, 256), bits=8)


def test_float_division_rounds_the_quotient_not_the_reciprocal():
    from verin import Float, settings

    a, b = Float(5, bits=6), Float(3, bits=6)
    with settings(bits=3):
        assert a / b == Float(Rational(7, 4))
        assert -a / b == Float(Rational(-7, 4))


def test_float_handles_a_transcendental_and_an_exact_special_value():
    from verin import Expression, Float, settings

    exp = Expression.parse("exp")

    with settings(bits=5):
        assert exp(Float(0)) == Float(1)
        assert exp(Float(1)) == Float(Rational(11, 4))


def test_numeric_does_not_sample_an_undefined_function():
    from verin import Function, PrecisionNotReached

    with pytest.raises(PrecisionNotReached):
        Function("unknown_numeric_function")(1).numeric(bits=12)


def test_precision_options_are_exclusive_on_both_layers():
    from verin import Float

    value = exact("0.5")
    with pytest.raises(ValueError, match="give digits or bits"):
        value.numeric(digits=2, bits=5)
    with pytest.raises(ValueError, match="give digits or bits"):
        Float(value, digits=2, bits=5)


@pytest.mark.parametrize("approximation", [False, True])
def test_numeric_repr_preserves_value_and_precision_across_settings(approximation):
    from verin import Expression, Float, Integer, InvalidArgument, settings

    source = Rational(1, 3)
    with settings(rounding="toward_positive_infinity"):
        value = source.numeric(digits=4) if approximation else Float(source, bits=3)
    with settings(bits=12, rounding="toward_negative_infinity"):
        assert eval(repr(value), {"Float": Float, "Rational": Rational, "Integer": Integer}) == value
        precision = "4 significant decimal digits" if approximation else "3 bits"
        assert f"Precision: {precision}" in value.describe()
        with pytest.raises(InvalidArgument, match="decimal numbers"):
            Expression.parse(str(value))


@pytest.mark.parametrize("whole", [4, 5, 6, 7, -4, -5, -6, -7])
@pytest.mark.parametrize("mode", ["nearest", "toward_positive_infinity", "toward_negative_infinity"])
def test_binary_midpoints_round_in_the_requested_direction(whole, mode):
    from verin import Float, settings

    # The two enclosing representable values at 3 bits are adjacent
    # quarters. Adding an eighth puts the exact result on their midpoint.
    lower = whole if whole > 0 else whole - 1
    upper = lower + 1
    even = lower if lower % 2 == 0 else upper
    expected = {"nearest": even, "toward_positive_infinity": upper,
                "toward_negative_infinity": lower}[mode]
    a = Float(Rational(whole, 4), bits=5)
    b = Float(Rational(1 if whole > 0 else -1, 8), bits=5)
    with settings(bits=3, rounding=mode):
        assert a + b == Float(Rational(expected, 4))


def test_arithmetic_identity_still_uses_current_precision():
    from verin import Float, settings

    value = Float(Rational(17, 16), bits=5)
    with settings(bits=3):
        assert value + 0 == Float(1)


@pytest.mark.parametrize(("text", "ratio"), [
    ("1e-5", (1, 100000)), ("2.5E3", (2500, 1)), ("-.25e+1", (-5, 2)),
    ("+12.e-2", (3, 25)),
])
def test_exact_decimal_exponents(text, ratio):
    assert exact(text) == Rational(*ratio)


def _binary64_cases():
    import math
    import random
    import struct
    import sys

    yield from [0.0, -0.0, 0.1, 0.1 + 0.2, -936.440650, sys.float_info.max,
                sys.float_info.min, math.ulp(0.0), -math.ulp(0.0)]
    rng = random.Random(1839)
    for _ in range(24):
        value, = struct.unpack(">d", rng.getrandbits(64).to_bytes(8, "big"))
        if math.isfinite(value):
            yield value


@pytest.mark.parametrize("value", tuple(_binary64_cases()))
def test_python_float_exact_repr_and_stored_round_trip(value):
    from fractions import Fraction
    import sys
    from verin import Float

    assert exact(value) == Rational(*Fraction(repr(value)).as_integer_ratio())
    stored = Float(value, bits=53, read_as="stored")
    assert stored == Float(Rational(*value.as_integer_ratio()), bits=53)
    assert float(stored) == value
    assert float(str(stored)) == value
    if value == 0 or abs(value) >= sys.float_info.min:
        assert Float(str(stored), bits=stored.bits, read_as="printed") == stored


def test_exact_offers_no_alternative_reading():
    with pytest.raises(TypeError, match="read_as"):
        exact(0.1, read_as="stored")


@pytest.mark.parametrize("value", [0.1, "0.1"])
def test_missing_read_as_displays_both_rounded_readings(value):
    from verin import Float, InvalidArgument, settings

    with settings(rounding="toward_zero"), pytest.raises(InvalidArgument) as raised:
        Float(value, bits=53)
    text = str(raised.value)
    assert 'read_as="printed" gives 7205759403792793/72057594037927936' in text
    assert 'read_as="stored" gives 3602879701896397/36028797018963968' in text
    assert "53 bits" in text


def test_float_distinguishes_single_rounding_from_double_rounding():
    from verin import Float

    assert Float("936.440650", bits=50, read_as="printed") != Float(
        "936.440650", bits=50, read_as="stored"
    )
    assert Float("2.5E3", digits=5, read_as="printed") == Float(2500, digits=5)
    assert Float("0.1", bits=53, read_as="stored") == Float(0.1, bits=53, read_as="stored")


def test_read_as_typo_and_inapplicable_option():
    from verin import Float, InvalidArgument, UnknownName

    with pytest.raises(UnknownName) as raised:
        Float(0.1, read_as="stord")
    assert raised.value.suggestions == ["stored"]
    with pytest.raises(InvalidArgument, match="does not apply"):
        Float(exact("0.1"), read_as="printed")


def test_arithmetic_refuses_implicit_float_with_a_conversion_hint():
    from verin import Symbol

    x = Symbol("x")
    with pytest.raises(TypeError, match=r'Float\(.*read_as.*exact\("0\.1"\)'):
        x + 0.1


def test_numpy_scalar_keeps_its_original_precision():
    np = pytest.importorskip("numpy")
    from verin import Float, InvalidArgument

    value = np.float32("0.1")
    with pytest.raises(InvalidArgument, match="read_as"):
        Float(value, bits=53)
    assert Float(value, bits=53, read_as="printed") == Float(Rational(1, 10), bits=53)
    assert Float(value, bits=53, read_as="stored") == Float(Rational(*value.as_integer_ratio()), bits=53)


@pytest.mark.parametrize(("real", "imaginary"), [(1, 2), (0, -1), (-3, 4)])
def test_exact_gaussian_value_has_a_point_rectangle(real, imaginary):
    from verin import ComplexInterval, Expression, Interval

    i = Expression.parse("ⅈ")
    rectangle = (real + imaginary * i).numeric(digits=5).enclosure
    assert isinstance(rectangle, ComplexInterval)
    assert rectangle.real == Interval(real, real)
    assert rectangle.imaginary == Interval(imaginary, imaginary)
    assert rectangle == ComplexInterval(real=rectangle.real, imaginary=rectangle.imaginary)
    names = {}
    exec(rectangle.to_python(), names)
    assert names["result"] == rectangle


@pytest.mark.parametrize("text", ["z**4+4*z**2+2", "z**4+6*z**2+1"])
def test_numeric_proves_the_axis_of_an_isolated_imaginary_root(text):
    from verin import Expression, Interval, Symbol

    root = Expression.parse(text).all_roots(Symbol("z"))[0]
    assert root.numeric(digits=12).enclosure.real == Interval(0, 0)


@pytest.mark.parametrize("text, imaginary", [
    ("log(1+I)+log(1-I)", False),
    ("(-1)**(1/4)+(-1)**(3/4)", True),
])
def test_numeric_reflection_pairs_establish_zero_components(text, imaginary):
    from verin import ComplexInterval, Expression, Interval

    box = Expression.parse(text).numeric(digits=12).enclosure
    if imaginary:
        assert box.real == Interval(0, 0)
    else:
        assert isinstance(box, Interval) and not isinstance(box, ComplexInterval)


@pytest.mark.parametrize("n,gap", [(3000, 1), (1_000_000, 3), (10**22, 8)])
def test_ratios_of_compact_factorials_cancel_without_expanding(n, gap):
    from math import prod
    from verin import Expression, Integer

    numerator = Expression.parse(f"factorial({n + gap})")
    denominator = Expression.parse(f"factorial({n})")
    expected = prod(range(n + 1, n + gap + 1))
    assert numerator / denominator == Integer(expected)
    assert denominator / numerator == Rational(1, expected)


@pytest.mark.parametrize("n", [1150, 2000])
def test_explicit_evaluation_materializes_a_compact_factorial(n):
    from math import factorial
    from verin import Expression, Integer, hold

    compact = Expression.parse(f"factorial({n})")
    expected = Integer(factorial(n))
    assert not isinstance(compact, Integer)
    assert compact.evaluate() == expected
    assert (hold(compact) + 1).evaluate() == Integer(factorial(n) + 1)


@pytest.mark.parametrize("exponent", [10000, 10001])
def test_explicit_evaluation_finishes_exact_power_arithmetic(exponent):
    from verin import Integer

    power = Integer(2) ** exponent
    assert not isinstance(power, Integer)
    assert (3 * power + 7).evaluate() == Integer(3 * (1 << exponent) + 7)
    assert (Integer(2) ** -exponent).evaluate() == Rational(1, 1 << exponent)


@pytest.mark.parametrize("bits", [3, 17, 53, 54, 64, 113, 257, 2048])
def test_decimal_prefix_rounds_the_exact_value_directly_to_binary64(bits):
    from fractions import Fraction
    import random
    from verin import Expression, Float, Integer

    rng = random.Random(bits)
    for exponent in (-1055, -100, 0, 303):
        n = (1 << (bits - 1)) | rng.getrandbits(bits - 1)
        n *= rng.choice((-1, 1))
        value = Fraction(n, 1 << (bits - 1)) * Fraction(2) ** exponent
        stored = Float(Rational(*value.as_integer_ratio()), bits=bits)
        shown = str(stored)
        assert shown.endswith("…") == (bits > 53)
        assert float(shown.removesuffix("…")) == float(value)
        assert eval(repr(stored), {"Expression": Expression, "Float": Float,
                                  "Integer": Integer, "Rational": Rational}) == stored


@pytest.mark.parametrize(("numerator", "denominator"), [
    ((1 << 53) + 1, 1 << 53),     # halfway above 1; round down to even
    ((1 << 53) + 3, 1 << 53),     # next halfway point; round up to even
    ((1 << 55) + 5, 1 << 55),     # strictly above the first midpoint
    ((5 << 53) + 1, 1 << 1128),   # strictly above a subnormal midpoint that would round down
    (3, 1 << 1075),               # exactly halfway between two subnormals
])
def test_decimal_prefix_handles_binary64_rounding_boundaries(numerator, denominator):
    from fractions import Fraction
    from verin import Float

    value = Float(Rational(numerator, denominator), bits=80)
    assert float(str(value).removesuffix("…")) == float(Fraction(numerator, denominator))


@pytest.mark.parametrize("bits", [4, 53, 100])
def test_approximation_decimal_is_the_rounding_certified_by_its_enclosure(bits):
    from fractions import Fraction
    from verin import Condition, Expression, pi

    value = pi.numeric(bits=bits)
    assert str(value) == "3.141592653589793…"
    # Compare with the complete interval obtained at sufficient precision,
    # not with a decimal approximation to its midpoint.
    tight = pi.numeric(bits=max(bits, 100)).enclosure
    lo, hi = eval(repr(tight), {"Interval": lambda lo, hi, *args, **kw: (lo, hi),
                               "Rational": Fraction, "Condition": Condition})
    assert float(lo) == float(hi) == float(str(value).removesuffix("…"))
    assert eval(repr(value), {"pi": pi, "Expression": Expression}) == value


@pytest.mark.parametrize(("sign", "square"), [
    (1, "5/4"),
    (-1, "5/4"),
    (1, "1+3/2^52+1/2^60"),  # just above a binary64 rounding boundary
    (1, "5*2^80"),            # outside the short witness's exponent range
])
def test_binary_root_approximation_contains_the_root_and_certifies_rounding(sign, square):
    from fractions import Fraction
    from pickle import dumps, loads
    from verin import Condition, Expression

    source = Expression.parse(f"{'' if sign > 0 else '-'}sqrt({square})")
    approximation = source.numeric(bits=53)
    restored = loads(dumps(approximation))
    assert restored == approximation
    assert restored.enclosure == approximation.enclosure
    lo, hi = eval(repr(restored.enclosure), {
        "Interval": lambda a, b, *_: (Fraction(a), Fraction(b)),
        "Condition": Condition,
        "Rational": Fraction,
        "Integer": int,
    })
    radicand = eval(repr(Expression.parse(square)), {"Rational": Fraction, "Integer": int})
    a, b = (lo, hi) if sign > 0 else (-hi, -lo)
    assert 0 < a <= b
    assert a * a <= radicand <= b * b
    assert float(lo) == float(hi)


@pytest.mark.parametrize("exponent", [-15000, 15000])
def test_decimal_outside_binary64_keeps_exact_rebuild_and_reports_range(exponent):
    from decimal import Decimal
    from verin import Expression, Float, Integer

    value = Float(Rational(1, 1 << -exponent) if exponent < 0 else Integer(1 << exponent), bits=60)
    shown = str(value)
    assert shown.endswith("…")
    assert Decimal(shown[:-1]) == round_to_17_significant_digits(exponent)
    assert "outside binary64 range" in value.describe()
    assert eval(repr(value), {"Expression": Expression, "Float": Float,
                              "Integer": Integer, "Rational": Rational}) == value


def round_to_17_significant_digits(exponent):
    from decimal import Decimal, localcontext

    with localcontext() as ctx:
        ctx.prec = 17
        return Decimal(2) ** exponent


@pytest.mark.parametrize(("name", "x", "first"), [("sin", 1, 1), ("cos", -2, 0)])
def test_high_precision_trigonometric_enclosure_contains_an_independent_series_bound(name, x, first):
    from fractions import Fraction
    from math import factorial
    from verin import Condition, Expression

    bits = 2200
    result = Expression.parse(f"{name}({x})").numeric(bits=bits)
    lo, hi = eval(repr(result.enclosure), {
        "Interval": lambda lo, hi, *ends: (lo, hi), "Condition": Condition, "Rational": Fraction,
    })
    # Alternating Taylor bounds with exact fractions at the unreduced
    # argument. The consecutive partial sums straddle the true result.
    previous = total = Fraction(0)
    for k in range(256):
        term = Fraction((-1)**k * x**(2*k + first), factorial(2*k + first))
        previous, total = total, total + term
        if abs(term) < Fraction(1, 1 << (bits + 80)):
            break
    assert lo <= min(total, previous) <= max(total, previous) <= hi
    assert hi - lo < Fraction(1, 1 << bits)


@pytest.mark.parametrize("bits", [53, 2200])
def test_fractional_power_encloses_the_positive_algebraic_value(bits):
    from fractions import Fraction
    from verin import Condition, Expression

    result = Expression.parse("(5/4)^(3/8)").numeric(bits=bits)
    lo, hi = eval(repr(result.enclosure), {
        "Interval": lambda lo, hi, *ends: (lo, hi), "Condition": Condition, "Rational": Fraction,
    })
    # On positive reals, taking eighth powers is strictly increasing.
    assert 0 < lo and lo**8 <= Fraction(125, 64) <= hi**8
    assert hi - lo < Fraction(1, 1 << bits)


@pytest.mark.parametrize(("numerator", "denominator", "digits"), [(5, 4, 1000), (5, 32, 53), (5, 512, 1025)])
def test_decimal_square_root_encloses_one_correctly_rounded_value(numerator, denominator, digits):
    from decimal import Decimal, localcontext
    from fractions import Fraction
    from verin import Condition, Expression

    enclosure = Expression.parse(f"sqrt({numerator}/{denominator})").numeric(digits=digits).enclosure
    lo, hi = eval(repr(enclosure), {
        "Interval": lambda lo, hi, *ends: (lo, hi), "Condition": Condition, "Rational": Fraction,
    })
    assert 0 < lo and lo**2 <= Fraction(numerator, denominator) <= hi**2
    with localcontext() as ctx:
        ctx.prec = digits
        expected = (Decimal(numerator) / Decimal(denominator)).sqrt()
        assert Decimal(lo.numerator) / Decimal(lo.denominator) == expected
        assert Decimal(hi.numerator) / Decimal(hi.denominator) == expected


def test_numeric_encloses_the_principal_root_of_a_complex_dyadic_point():
    from fractions import Fraction
    from verin import Condition, Expression

    a, b = Fraction(5, 4), Fraction(-3, 8)
    rectangle = Expression.parse(f"sqrt({a} + ({b})*I)").numeric().enclosure
    namespace = {"Interval": lambda lo, hi, *ends: (lo, hi),
                 "Condition": Condition, "Rational": Fraction}
    u, v = (eval(repr(part), namespace) for part in (rectangle.real, rectangle.imaginary))
    assert u[0] > 0 and v[1] < 0
    norm_squared = a*a + b*b
    for (lo, hi), offset in [(u, -a), ((-v[1], -v[0]), a)]:
        # The exact positive component x obeys 2*x² + offset = |a + bi|.
        lower, upper = 2*lo*lo + offset, 2*hi*hi + offset
        assert 0 < lower and lower**2 <= norm_squared <= upper**2


@pytest.mark.parametrize(("midpoint", "below", "above", "digits", "delta_bits"), [
    ("9.95", "9.9", "10", 2, 48),
    ("10.5", "10", "11", 2, 48),
    ("-0.0995", "-0.099", "-0.10", 2, 48),
    ("9." + "9" * 69 + "5", "9." + "9" * 69, "10", 70, 300),
    ("1." + "2" * 149 + "5", "1." + "2" * 149, "1." + "2" * 148 + "3", 150, 530),
])
def test_decimal_numeric_refines_an_enclosure_across_a_rounding_cell(
    midpoint, below, above, digits, delta_bits,
):
    from decimal import Decimal, localcontext
    from fractions import Fraction
    from verin import Condition, Expression

    boundary = Fraction(midpoint)
    for side, wanted in [(-1, below), (1, above)]:
        square = boundary**2 + side * Fraction(1, 1 << delta_bits)
        sign = "-" if boundary < 0 else ""
        result = Expression.parse(f"{sign}sqrt({square})").numeric(digits=digits)
        lo, hi = eval(repr(result.enclosure), {
            "Interval": lambda lo, hi, *ends: (lo, hi), "Condition": Condition, "Rational": Fraction,
        })
        small, large = (abs(hi), abs(lo)) if boundary < 0 else (lo, hi)
        assert 0 < small and small**2 <= square <= large**2
        with localcontext() as ctx:
            ctx.prec = digits
            assert Decimal(lo.numerator) / Decimal(lo.denominator) == Decimal(wanted)
            assert Decimal(hi.numerator) / Decimal(hi.denominator) == Decimal(wanted)


@pytest.mark.parametrize("mode", [
    "nearest", "toward_zero", "toward_positive_infinity", "toward_negative_infinity",
])
@pytest.mark.parametrize(("n", "e", "m", "f", "bits"), [
    ((1 << 52) + 1, -52, -(1 << 52) + 1, -52, 53),  # cancellation and wide product
    (1, 0, 1, -53, 53),  # addition halfway; subtraction in the binade below
    (-9, -85, 5, -7, 53),  # alignment can decline to arbitrary precision
    ((1 << 52) - 1, 20, 9, -3, 4),  # inexpensive quotient with a sticky bit
    (7, -2, 3, 0, 120),  # extended precision
])
def test_float_arithmetic_matches_rounding_an_exact_ratio(mode, n, e, m, f, bits):
    from fractions import Fraction
    from operator import add, mul, sub, truediv
    from verin import Float, settings

    a = n * Fraction(2)**e
    b = m * Fraction(2)**f
    rational = lambda value: Rational(value.numerator, value.denominator)
    left, right = (Float(rational(x), bits=53) for x in [a, b])
    with settings(bits=bits, rounding=mode):
        for op in [add, sub, mul, truediv]:
            expected = Float(rational(op(a, b)))
            assert op(left, right) == expected
            assert op(left, rational(b)) == expected
            assert op(rational(a), right) == expected
