"""The structural operations from Python: the generated `free_symbols`,
`operation_count`, `substitute`, `substitute_exact`, and `lift_repeated`
methods. The behaviour is tested in Rust (crates/rewriting/tests)."""

from datetime import timedelta

import pytest

from verin import Expression, InvalidArgument, Matrix, Symbol

x = Symbol("x")
y = Symbol("y")
z = Symbol("z")


def test_free_symbols_in_canonical_order():
    assert (z * x + Expression.parse("sin(y)")).free_symbols() == [x, y, z]
    assert Expression.parse("for_all(x, x + y = 0)").free_symbols() == [y]


def test_operation_count_per_occurrence_or_unique():
    e = Expression.parse("sin(x + y)*cos(x + y)")
    assert e.operation_count() == 5
    assert e.operation_count(unique=True) == 4
    assert (x * y * z).operation_count() == 2


def test_substitute_replaces_all_at_once():
    assert (x + 2 * y).substitute({x: y, y: x}) == y + 2 * x
    assert Matrix([[x], [x * y]]).substitute({x: 3}) == Matrix([[3], [3 * y]])


def test_other_keys_need_substitute_exact():
    with pytest.raises(InvalidArgument):
        Expression.parse("sin(x + y)").substitute({x + y: z})
    assert Expression.parse("sin(x + y)").substitute_exact({x + y: z}) == Expression.parse("sin(z)")


def test_lift_repeated_returns_the_reduced_expression_then_definitions():
    e = Expression.parse("(sin(x/y) + x/y - exp(y))*(x/y - exp(y))")
    reduced, first, ratio, second, shared = e.lift_repeated()
    assert ratio == x / y
    assert str(shared) == f"{first} - exp(y)"
    assert reduced.substitute({second: shared}).substitute({first: ratio}) == e
    assert x.lift_repeated() == [x]


def test_substitute_exact_releases_a_hold():
    from verin import hold

    held = hold(x)
    value = held + x
    assert str(value) == "x + x"
    assert eval(repr(value), {"hold": hold, "x": x}) == value
    assert value.substitute_exact({held: x}) == 2 * x
    assert value.evaluate() == 2 * x


def test_evaluate_releases_a_held_parse_and_preserves_its_guard():
    text = "(x + x)/x"
    value = Expression.parse(text, hold=True)
    ready = Expression.parse(text)
    assert value != ready
    assert value.evaluate() == ready
    assert ready.evaluate() == ready
    assert not ready.allows(x.equal_to(0))


@pytest.mark.parametrize("count", [1, 20])
def test_evaluate_combines_holds_in_a_deferred_result(count):
    from verin import hold

    condition = x > 0
    terms = [x + k for k in range(count)]
    value = sum(hold(term) + term for term in terms).assume.lazy(condition)
    assert value.is_deferred
    assert value.evaluate() == (2 * count * x + count * (count - 1)).assume(condition)


def test_evaluate_releases_holds_and_continues_a_stopped_call():
    from verin import hold

    stopped = Expression.parse('incomplete("time limit", integral(x, x))')
    value = hold(x) + x + stopped
    assert not value.is_complete()
    assert value.evaluate() == 2 * x + x**2 / 2


@pytest.mark.parametrize("method", ["free_symbols", "operation_count", "to_text"])
@pytest.mark.parametrize("budget, reason", [(timedelta(0), "time_limit"), ({"memory": 0}, "memory_limit")])
def test_scalar_or_collection_budget_returns_inspectable_expression(method, budget, reason):
    source = x + 2 * y
    operation = getattr(source, method)
    partial = operation(budget=budget)
    assert isinstance(partial, Expression)
    assert not partial.is_complete()
    (part,) = partial.incomplete_parts()
    assert part.part == partial
    assert part.reason == reason
    assert part.hint in partial.describe()
    assert part.reason in partial._repr_html_()
    assert Expression.parse(str(partial)) == partial
    assert operation(budget=timedelta(seconds=1)) == operation()
