"""Conditions from Python: comparison operators, the relation methods, `&`,
`|`, `~`, `bool` raising, and `.assume`."""

import pytest

from verin import (
    Condition,
    Integer,
    Interval,
    NonnegativeReals,
    Rational,
    Reals,
    Symbol,
    UsageError,
)

x = Symbol("x")
y = Symbol("y")
t = Symbol("t")


@pytest.mark.parametrize(
    ("built", "method"),
    [
        (x < y, x.less_than(y)),
        (x <= y, x.less_than_or_equal_to(y)),
        (x > y, x.greater_than(y)),
        (x >= y, x.greater_than_or_equal_to(y)),
    ],
)
def test_comparison_operators_build_the_relation_methods_conditions(built, method):
    assert isinstance(built, Condition)
    assert built == method


def test_equality_stays_structural():
    assert (x == y) is False
    assert (x != y) is True
    assert isinstance(x.equal_to(y), Condition)
    assert isinstance(x.not_equal_to(y), Condition)


def test_python_ints_compare_from_either_side():
    assert (x < 1) == x.less_than(1)
    assert (0 < x) == x.greater_than(0)


def test_logic_operators_combine_conditions():
    both = (x > 0) & (x < 1)
    assert isinstance(both, Condition)
    assert str(both) == "x > 0 ∧ x < 1"
    assert isinstance((x > 0) | (x < -1), Condition)
    assert isinstance(~(x > 0), Condition)
    assert isinstance((x > 0).implies(x >= 0), Condition)


def test_a_python_bool_where_a_condition_belongs_teaches_equal_to():
    with pytest.raises(UsageError, match="equal_to"):
        (x > 0) & (x == Integer(1))


def test_a_condition_has_no_truth_value():
    with pytest.raises(UsageError, match="always"):
        bool(x < 1)
    with pytest.raises(UsageError):
        0 < x < 1


def test_membership():
    member = x.element_of(Reals)
    assert isinstance(member, Condition)
    assert str(member) == "x ∈ ℝ"


def test_the_constants():
    assert isinstance(Condition.true, Condition)
    assert str(Condition.true) == "true"
    assert str(Condition.false) == "false"


@pytest.mark.parametrize(
    "condition",
    [
        x < y,
        x <= 1,
        x > Rational(1, 2),
        x >= 0,
        x.not_equal_to(0),
        x.element_of(Reals),
        x.element_of(Interval(0, 1, right_open=True)),
        (x > 0) & (x < 1),
        (x > 0) | (y > 0),
        ~(x > 0),
        (x > 0).implies(x >= 0),
        Condition.true,
    ],
    ids=repr,
)
def test_eval_of_repr_gives_the_condition_back(condition):
    names = {
        "x": x,
        "y": y,
        "Rational": Rational,
        "Reals": Reals,
        "Interval": Interval,
        "Condition": Condition,
    }
    assert eval(repr(condition), names) == condition


def test_a_root_of_a_square_assumed_nonnegative_is_the_symbol_with_its_guard():
    root = (t**2) ** Rational(1, 2)
    assumed = root.assume(t >= 0)
    assert str(assumed) == "t  (t ≥ 0)"
    assert assumed == t.assume(t >= 0)


def test_a_declared_domain_gives_the_same_rewrite_without_a_guard():
    s = Symbol("s", domain=NonnegativeReals)
    assert (s**2) ** Rational(1, 2) == s


def test_a_guard_reaches_python_on_a_quotient():
    assert str(x / x) == "1  (x ≠ 0)"
    assert (x / x) == Integer(1).assume(x.not_equal_to(0))


def test_decisions_distinguish_witnesses_from_universal_facts():
    from verin import Unknown

    assert (x > 0).always() is False
    assert (x > 0).sometimes() is True
    assert (x / x).equal_to(1).always() is True
    assert (x / x).equal_to(0).sometimes() is False
    assert (x > 0).assume(x > 0).always() is True
    assert ((x > 0) & (x < 0)).sometimes() is False
    assert Condition.true.always() is True
    assert Condition.false.sometimes() is False
    # This bounded search has no algebraic witness for sqrt(2).
    answer = (x**2).equal_to(2).sometimes()
    assert answer is Unknown
    with pytest.raises(UsageError, match="Unknown"):
        bool(answer)


@pytest.mark.parametrize("a,b", [(0, 0), (1, 0), (-3, 4)])
def test_symbolic_bounds_transmit_contradictions(a, b):
    from verin import Undefined

    u = Symbol("cycle_u", domain=Reals)
    v = Symbol("cycle_v", domain=Reals)
    if a <= b:
        limit = (u <= a) & (v >= b)
        assert (limit & (u > v)).sometimes() is False
        restricted = u.assume(limit)
        assert restricted.allows(u > v) is False
        with pytest.raises(Undefined):
            restricted.assume(u > v)
    else:
        # A strict order can hold when the bounds leave a gap.
        assert ((u <= a) & (v >= b) & (u > v)).sometimes() is True


@pytest.mark.parametrize("equal", [True, False])
def test_a_stopped_predicate_does_not_assert_either_decision(equal):
    from datetime import timedelta

    condition = x.equal_to(x if equal else x + 1)
    result = condition.always(budget=timedelta(0))
    parts = result.incomplete_parts()
    assert not result.is_complete()
    assert [part.reason for part in parts] == ["time_limit"]
    with pytest.raises(UsageError):
        bool(result)
    assert condition.always() is equal


def test_dry_run_uses_the_values_domain_and_teaches_condition_syntax():
    restricted = x.assume(x > 0)
    assert restricted.allows(x < 0) is False
    assert restricted.allows(x.equal_to(2)) is True
    assert (1 / x).allows(x.equal_to(0)) is False
    assert x.allows(x < 0) is True
    with pytest.raises(UsageError, match="equal_to"):
        x.allows(x == Integer(0))


def test_refinement_is_targeted_eager_lazy_and_before_simplify():
    from verin import LazyExpression

    condition = x.equal_to(3)
    value = (x + 1) * (y + 1)
    expected = (4 * (y + 1)).assume(condition)
    cheap = value.assume(condition)
    assert cheap != expected
    assert value.assume(condition, refine=True) == expected
    assert cheap.simplify() == expected
    pending = value.assume.lazy(condition, refine=True)
    assert isinstance(pending, LazyExpression)
    assert pending.evaluate() == expected
    assert (x + 1).equal_to(4).always() is False


def test_assume_does_not_evaluate_the_dead_pole():
    from verin import Piecewise

    value = Piecewise((1 / x, x.not_equal_to(0)), otherwise=7)
    zero = x.equal_to(0)
    assert value.assume(zero) == Integer(7).assume(zero)


def test_decisions_respect_open_intervals_and_relative_complements():
    u = Symbol("u_decision", domain=Interval(10, 11, True, True))
    assert (u > 10).always() is True
    assert (u < 11).sometimes() is True
    assert u.allows(u.equal_to(10)) is False
    assert ((u > 10) | (u <= 10)).always() is True
    assert (x > 0).implies(x >= 0).always() is True
    assert (x > 100).sometimes() is True
    assert Integer(12).element_of(Interval(10, 11)).sometimes() is False


def test_decisions_fail_closed_under_evidence_requirements():
    from verin import InsufficientEvidence, settings

    with settings(minimum_evidence="verin_proved"):
        with pytest.raises(InsufficientEvidence, match="exact point"):
            (x > 0).sometimes()
        with pytest.raises(InsufficientEvidence, match="domain facts"):
            x.equal_to(x).always()


def test_a_decisive_prefix_does_not_require_a_defined_suffix():
    zero = x.equal_to(0)
    c = zero | (1 / x > 0)
    assert c.assume(zero, refine=True).sometimes() is True


def test_describe_reports_a_values_domain_facts_and_guard():
    from verin import PositiveReals, Symbol

    x = Symbol("describe_condition_x", domain=PositiveReals)
    condition = x < 10
    description = x.assume(condition).describe()
    assert str(PositiveReals) in description
    assert "positive" in description
    assert str(condition) in description.split("Guards:", 1)[1]
    assert "no evidence attached" in description


@pytest.mark.parametrize("count", [2, 4, 9])
def test_lifted_guards_rewrite_only_the_reachable_siblings(count):
    root = (t**2) ** Rational(1, 2)
    unrelated = (x**2) ** Rational(1, 2)
    guard = t >= 0
    value = root.assume(guard) + unrelated
    for _ in range(count - 1):
        value += root
    assert value == (Integer(count) * t + unrelated).assume(guard)
    assert (root + root.assume(guard)) == (2 * root).assume(guard)


def test_lifted_guards_stop_at_piecewise_branches():
    from verin import Piecewise

    root = (t**2) ** Rational(1, 2)
    value = Piecewise((root, x > 0), otherwise=0)
    combined = Integer(3).assume(t >= 0) + value
    # Under the guard the value is right on both branches, but the guard
    # has not entered or rewritten the held branch body.
    assert repr(root) in repr(combined)
    assert combined.substitute({t: 2, x: 1}).equal_to(5).always() is True
    assert combined.substitute({t: 2, x: -1}).equal_to(3).always() is True
