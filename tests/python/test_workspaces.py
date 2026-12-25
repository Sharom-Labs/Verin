"""`with Workspace():` isolation."""

import pytest

from verin import (
    Condition,
    Expression,
    PositiveReals,
    Rational,
    Symbol,
    Workspace,
    WorkspaceMismatch,
)

x = Symbol("x")


def test_values_made_inside_belong_to_the_workspace_and_outlive_the_block():
    with Workspace():
        inner = Symbol("x")
    assert inner != x
    assert str(inner + 1) == "x + 1"


def test_combining_symbols_from_two_workspaces_raises():
    with Workspace():
        inner = Symbol("x")
    with pytest.raises(WorkspaceMismatch):
        inner + x


def test_values_without_symbols_work_in_any_workspace():
    with Workspace():
        t = Symbol("t", domain=PositiveReals)
        assert (t**2) ** Rational(1, 2) == t
        assert isinstance(t.element_of(PositiveReals) & Condition.true, Condition)


def test_a_name_can_mean_different_symbols_in_different_workspaces():
    with Workspace():
        Symbol("w", domain=PositiveReals)
    Symbol("w")


def test_workspaces_nest_and_restore():
    outer, inner = Workspace(), Workspace()
    with outer:
        a = Symbol("a")
        with inner:
            b = Symbol("a")
        c = Symbol("a")
    assert a == c
    assert a != b


def test_restart_rejects_old_values_and_pending_computations(tmp_path):
    from verin import Integer, Matrix, StaleExpression

    workspace = Workspace()
    with workspace:
        old = Symbol("k", domain=PositiveReals)
        old_integer = Integer(2)
        pending = Matrix([[1, 2], [3, 4]]).inverse()
        expand = (old + 1).expand
        hash(old)  # Even an already used key becomes stale.
        workspace.restart()
        new = Symbol("k")  # The old domain definition was discarded.
        assert str(new + 1) == "k + 1"
        for observe in (
            lambda: str(old), lambda: hash(old), lambda: old == new,
            lambda: old + 1, lambda: new + old, lambda: pending.evaluate(),
            lambda: pending.is_deferred, lambda: new + old_integer,
            expand, expand.lazy,
            lambda: workspace.save(tmp_path / "old.verin", stale=old),
        ):
            with pytest.raises(StaleExpression, match="before the workspace was restarted"):
                observe()
    # A stale symbol-free value is rejected even on the foreign-copy path.
    with pytest.raises(StaleExpression):
        x + old_integer
    assert str(x + 1) == "x + 1"


def test_a_value_with_shared_parts_moves_to_another_workspace():
    def tower():
        value = Expression.parse("(t ↦ t)")
        for _ in range(60):
            value = Expression.parse("((f, g) ↦ (f, g))")(value, value)
        return value

    # Written out it has 2^60 parts.
    outside = tower()
    with Workspace():
        assert Expression.parse("(f ↦ f)")(outside) == tower()
