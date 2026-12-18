import pytest

from verin import Rational, exact


def test_exact_decimal_is_a_rational_not_a_rounded_float():
    assert exact("0.1000000000000000000001") == Rational(
        1000000000000000000001, 10000000000000000000000
    )


@pytest.mark.parametrize("text", ["1 + 2", "-.", "1.2.3"])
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
