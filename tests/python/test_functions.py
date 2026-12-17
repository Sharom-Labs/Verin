"""Undefined functions from Python: declaring, calling, the call's parts,
printing round trips, derivatives, substitution, and saving. The
mathematics is tested in Rust (crates/calculus/tests)."""

import pytest

from cedar import (
    Complexes,
    Expression,
    Function,
    FunctionCall,
    Functions,
    InvalidArgument,
    NameConflict,
    Reals,
    Symbol,
    Workspace,
    derivative_of,
    load,
)

t = Symbol("t")
q1 = Function("q1", arity=1)
u1 = Function("u1", arity=1, codomain=Reals)


def test_declaring_and_calling():
    assert isinstance(q1, Function)
    call = q1(t)
    assert isinstance(call, FunctionCall)
    assert str(call) == "q1(t)"
    assert call.function == q1
    assert call.arguments == (t,)
    assert Function("q1", arity=1) == q1


def test_builtin_calls_have_parts_too():
    e = Expression.parse("sin(t)")
    assert isinstance(e.function, Function)
    assert e.function(t) == e
    assert e.arguments == (t,)


def test_names_are_shared_with_symbols():
    with Workspace():
        Symbol("g")
        with pytest.raises(NameConflict):
            Function("g")
        Function("h", arity=2)
        with pytest.raises(NameConflict):
            Function("h", arity=1)


def test_arity_and_codomain():
    with pytest.raises(InvalidArgument):
        q1(t, t)
    assert str(u1(t).derivative(t) - u1(t).derivative(t)) == "0"
    assert Functions(Reals, 1) == Functions(codomain=Reals, arity=1)
    assert Functions() == Functions(Complexes)


def test_derivatives_print_and_read_back():
    e = (q1(t) ** 2).derivative(t)
    assert str(e) == "2·q1(t)·q1′(t)"
    assert Expression.parse(str(e)) == e
    assert e.to_latex() == "2 \\mathit{q1}\\left(t\\right) \\mathit{q1}'\\left(t\\right)"
    assert repr(q1(t).derivative(t)) == "derivative_of(q1, 1)(t)"
    assert eval(repr(e)) == e
    f = Function("f", arity=2)
    x = Symbol("x")
    g = f(x, t).derivative(x)
    assert str(g) == "∂₁f(x, t)"
    assert Expression.parse(str(g)) == g
    assert derivative_of(f, 1)(x, t) == g


def test_derivative_with_respect_to_a_call():
    e = q1(t) ** 2 + t * q1(t).derivative(t)
    assert str(e.derivative(q1(t))) == "2·q1(t)"
    assert str(e.derivative(q1(t).derivative(t))) == "t"
    with pytest.raises(InvalidArgument):
        e.derivative(q1)


def test_substituting_calls():
    x = Symbol("x")
    e = (q1(t) ** 2).derivative(t)
    assert str(e.substitute({q1(t): x})) == "2·x·q1′(t)"
    assert str(e.substitute({q1(t).derivative(t): u1(t), q1(t): x})) == "2·x·u1(t)"


def test_saving_and_loading(tmp_path):
    path = tmp_path / "work.cedar"
    with Workspace() as workspace:
        p = Function("p", arity=1, codomain=Reals)
        s = Symbol("s")
        motion = p(s).derivative(s) * p(s)
        workspace.save(path, motion=motion)
    work = load(path)
    loaded = work["motion"]
    assert str(loaded) == "p(s)·p′(s)"
