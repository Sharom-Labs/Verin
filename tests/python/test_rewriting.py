"""Rules use the same approved keywords as a one-off rewrite."""

import pytest

from verin import Complexes, Expression, Integer, InvalidArgument, Reals, Rule, Symbol, pattern_variables


def test_rule_and_one_off_rewrite_agree_when_where_is_proved():
    x = Symbol("rule_x", domain=Reals)
    (a,) = pattern_variables("a", domain=Reals)
    sin = Expression.parse("sin")
    rewrite = Rule(sin(a), becomes=a, where=a.equal_to(x))

    assert isinstance(rewrite, Expression)
    assert sin(x).replace_matching(rewrite) == x
    assert sin(x).replace_matching(sin(a), becomes=a, where=a.equal_to(x)) == x
    assert sin(x).replace_matching([Rule(sin(a), becomes=a, where=a > 0)]) == sin(x)
    assert rewrite.as_equation().is_complete()


def test_rule_requires_becomes_as_a_keyword():
    (a,) = pattern_variables("a")
    with pytest.raises(TypeError, match="becomes"):
        Rule(a)
    with pytest.raises(TypeError):
        Rule(a, 2)


def test_where_requires_a_symbolic_condition_not_python_equality():
    a, b = pattern_variables("a b")
    with pytest.raises(InvalidArgument, match=r"a\.equal_to\(b\)"):
        Rule(a + b, becomes=a, where=a == b)


@pytest.mark.parametrize("bound", [False, True])
def test_rule_round_trips_with_the_approved_constructor(bound):
    (a,) = pattern_variables("a")
    sin = Expression.parse("sin")
    original = Rule(sin(a), becomes=a) if bound else Rule(Integer(2), becomes=3)
    namespace = {"Rule": Rule, "sin": sin, "pattern_variables": pattern_variables,
                 "Complexes": Complexes, "Integer": Integer}
    assert eval(repr(original), namespace) == original
    assert Expression.parse(str(original)) == original
