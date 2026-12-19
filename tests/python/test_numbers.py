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


def test_float_division_rounds_the_quotient_not_the_reciprocal():
    from verin import Expression, Float, settings

    a, b = Float(5, bits=6), Float(3, bits=6)
    with settings(bits=3):
        assert a / b == Float(Rational(7, 4))
        assert -a / b == Float(Rational(-7, 4))
        assert Expression.parse(f"{a}/{b}") == a / b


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
def test_numeric_values_print_with_explicit_precision(approximation):
    from verin import Expression, Float, Integer, settings

    source = Rational(1, 3)
    with settings(rounding="toward_positive_infinity"):
        value = source.numeric(digits=4) if approximation else Float(source, bits=3)
    with settings(bits=12, rounding="toward_negative_infinity"):
        assert Expression.parse(str(value)) == value
        assert eval(repr(value), {"Float": Float, "Rational": Rational, "Integer": Integer}) == value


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
    from verin import Expression, Float, settings

    value = Float(Rational(17, 16), bits=5)
    with settings(bits=3):
        assert value + 0 == Float(1)
        assert Expression.parse(f"{value} + 0") == Float(1)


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
    from verin import Float

    assert exact(value) == Rational(*Fraction(repr(value)).as_integer_ratio())
    stored = Float(value, bits=53, read_as="stored")
    assert stored == Float(Rational(*value.as_integer_ratio()), bits=53)
    assert float(stored) == value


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
