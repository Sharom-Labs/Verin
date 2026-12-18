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
