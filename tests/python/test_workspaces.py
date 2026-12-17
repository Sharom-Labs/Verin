"""`with Workspace():` isolation."""

import pytest

from cedar import (
    Condition,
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
