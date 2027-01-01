"""Undefined functions from Python: declaring, calling, the call's parts,
printing round trips, derivatives, substitution, and saving. The
mathematics is tested in Rust (crates/calculus/tests)."""

import pytest

from verin import (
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
    path = tmp_path / "work.verin"
    with Workspace() as workspace:
        p = Function("p", arity=1, codomain=Reals)
        s = Symbol("s")
        motion = p(s).derivative(s) * p(s)
        workspace.save(path, motion=motion)
    work = load(path)
    loaded = work["motion"]
    assert str(loaded) == "p(s)·p′(s)"


def test_operator_identity_and_named_declarations():
    from verin import Operator

    identity = Operator.from_formula(lambda f: f)
    assert isinstance(identity, Function)
    assert identity.is_linear is True
    assert identity(q1) == q1
    assert identity == Operator.from_formula(lambda g: g)
    assert hash(identity) == hash(Operator.from_formula(lambda g: g))
    with pytest.raises(InvalidArgument):
        identity(q1(t))
    named = Operator.from_formula("Identity", lambda f: f)
    assert str(named) == "Identity"
    assert named != identity
    assert named == Operator.from_formula("Identity", lambda g: g)
    with pytest.raises(NameConflict):
        Operator.from_formula("Identity", lambda f: derivative_of(f, 1))


def test_an_operator_declared_inside_a_formula_keeps_the_outer_input():
    from verin import Operator

    first = Operator.from_formula(lambda f: Operator.from_formula(lambda g: f))
    second = Operator.from_formula(lambda f: Operator.from_formula(lambda g: g))
    assert first(u1)(q1) == u1
    assert second(u1)(q1) == q1

    def fails(f):
        raise RuntimeError("no formula")

    with pytest.raises(RuntimeError, match="no formula"):
        Operator.from_formula(fails)
    assert Operator.from_formula(lambda f: f) == second(u1)


def test_operator_composition_is_application_in_order():
    from verin import Operator

    sin = Expression.parse("sin(t)").function

    derivative = Operator.from_formula("D", lambda f: derivative_of(f, 1))
    replace = Operator.from_formula(lambda f: sin)
    identity = Operator.from_formula(lambda f: f)
    assert derivative.is_linear is True
    assert (derivative * derivative).is_linear is True
    assert (derivative * replace)(q1) != (replace * derivative)(q1)
    for a, b in [(identity, derivative), (derivative, derivative), (derivative, replace)]:
        composed = a * b
        assert isinstance(composed, Operator)
        assert composed(q1) == a(b(q1))
        assert eval(repr(composed), globals() | locals()) == composed
    assert (identity * derivative) * replace == identity * (derivative * replace)
    assert (derivative * derivative)(q1)(t) == q1(t).derivative(t, 2)


def test_a_composition_does_not_hide_an_undefined_intermediate():
    from verin import Operator

    sin = Expression.parse("sin(t)").function

    second_partial = Operator.from_formula(lambda f: derivative_of(f, 2))
    replace = Operator.from_formula(lambda f: sin)
    with pytest.raises(InvalidArgument, match="no argument 2"):
        (replace * second_partial)(q1)


def test_operator_save_load_preserves_type_and_application(tmp_path):
    from verin import Operator

    path = tmp_path / "operators.verin"
    with Workspace() as workspace:
        derivative = Operator.from_formula("D", lambda f: derivative_of(f, 1))
        workspace.save(path, derivative=derivative, second=derivative * derivative)
    with Workspace():
        work = load(path, merge=True)
        f = Function("f", arity=1)
        assert isinstance(work["second"], Operator)
        assert work["derivative"] == Operator.from_formula("D", lambda f: derivative_of(f, 1))
        assert work["second"](f) == derivative_of(derivative_of(f, 1), 1)


def test_operator_linearity_and_code_for_constant_maps():
    from verin import Operator

    zero = Expression.parse("(#1 ↦ 0)")
    one = Expression.parse("(#1 ↦ 1)")
    assert Operator.from_formula(lambda f: zero).is_linear is True
    constant = Operator.from_formula(lambda f: one)
    assert constant.is_linear is False
    assert eval(repr(constant), globals() | locals()) == constant
    _operator_input = Function("_operator_input", arity=1)
    captured = Operator.from_formula(lambda f: _operator_input)
    assert captured(q1) == _operator_input
    assert eval(repr(captured), globals() | locals()) == captured


def test_table_function_uses_exact_keys_and_leaves_misses_unevaluated():
    from fractions import Fraction
    from verin import Integer, Rational

    table = Function.from_table({(1, 2): 3, (Fraction(1, 2), 1): 7})
    assert isinstance(table, Function)
    assert table(1, 2) == Expression.parse("3")
    assert table(Expression.parse("1/2"), 1) == Expression.parse("7")
    assert table(2, 1) != table(1, 2)
    assert not isinstance(table(2, 1), Integer)
    z = Symbol("table_lookup_arg")
    assert table(z, 2).substitute({z: 1}) == Integer(3)
    assert eval(repr(table(2, 1))) == table(2, 1)
    with pytest.raises(InvalidArgument):
        table(1)
    with pytest.raises(InvalidArgument, match="arity"):
        Function.from_table({(1,): 2, (1, 2): 3})


def test_table_function_survives_round_trip_and_workspace_translation(tmp_path):
    from verin import Integer, save

    table = Function.from_table({(2,): 3, (1,): 5})
    assert table == Function.from_table({(1,): 5, (2,): 3})
    assert eval(repr(table)) == table
    path = tmp_path / "table.verin"
    save(path, table=table)
    with Workspace():
        restored = load(path, merge=True)["table"]
        assert isinstance(restored, Function)
        assert restored(1) == Integer(5)
        assert restored(2) == Integer(3)


def test_nullary_table_function():
    from verin import Integer

    table = Function.from_table({(): 13})
    assert table() == Integer(13)
    with pytest.raises(InvalidArgument):
        table(1)


def test_a_function_that_returns_a_function_applies_twice():
    subtract = Expression.parse("(x ↦ (y ↦ x - y))")
    assert subtract(5)(3) == 2
    x, y = Symbol("x"), Symbol("y")
    assert subtract(y)(x) == y - x


def test_a_parameter_inside_an_integral_or_a_sum():
    x = Symbol("x")
    power = Expression.parse("(t ↦ integral((u ↦ u^t), (0, 1)))")
    assert power(x).free_symbols() == [x]
    total = Expression.parse("(t ↦ sum((u ↦ u·t), (1, 2)))")
    assert total(2) == Expression.parse("sum((u ↦ 2·u), (1, 2))") != total(3)
    # A function put into a sum does not take the sum's index for its own.
    put, y, n, m = Function("put"), Symbol("y"), Symbol("n"), Symbol("m")

    def twice(value):
        return (value * y).sum(y, over=(1, n)).sum(x, over=(1, m))

    assert twice(put(x)).substitute({put: total}) == twice(total(x))


def test_a_quantifier_in_a_function_does_not_capture_the_argument():
    k, n = Symbol("k"), Symbol("n")
    even = Expression.parse("(x ↦ exists(k, x = 2·k))")
    assert even(n).free_symbols() == [n]
    with pytest.raises(InvalidArgument, match="rename the bound symbol"):
        even(k)


def test_a_function_calls_itself():
    count = Expression.parse("((r, n) ↦ Piecewise((0, n ≤ 0), otherwise=r(r, n - 1) + 1))")
    assert count(count, 70) == 70
    twice = Expression.parse("(f ↦ f(f))")
    with pytest.raises(InvalidArgument, match="levels deep"):
        twice(twice)


def test_the_variable_of_a_limit_is_not_captured():
    x, a = Symbol("x"), Symbol("a")
    scoped = Function("scoped")
    limit = scoped(a * x).limit(x, to=0)
    assert limit.free_symbols() == [a, scoped]
    assert limit.substitute({x: 3}) == limit
    with pytest.raises(InvalidArgument, match="rename the bound symbol"):
        limit.substitute({scoped: Expression.parse("(t ↦ t + x)")})
    with pytest.raises(InvalidArgument, match="rename the bound symbol"):
        limit.substitute({a: x})
    assert limit.sum(x, over=(1, 2)) == limit + limit
    assert limit.sum(a, over=(1, 2)) == sum(scoped(n * x).limit(x, to=0) for n in (1, 2))


def test_the_unknown_of_an_unsolved_equation_is_not_captured():
    x, a = Symbol("x"), Symbol("a")
    scoped = Function("scoped")
    unsolved = Expression.parse("(a ↦ solve((x^5 + a*x + scoped(x) = 0,), (x,)))")
    assert unsolved(a).free_symbols() == [a, scoped]
    assert unsolved(a).substitute({x: 3}) == unsolved(a)
    with pytest.raises(InvalidArgument, match="rename the bound symbol"):
        unsolved(x)


def test_an_integral_that_is_not_computed_has_no_value_at_a_point():
    x, y, a = Symbol("x"), Symbol("y"), Symbol("a")
    scoped = Function("scoped")
    integral = (a * scoped(x)).integrate(x)
    assert integral.substitute({x: y}) == (a * scoped(y)).integrate(y)
    with pytest.raises(InvalidArgument, match="no value at a point"):
        integral.substitute({x: 3})


def test_a_pattern_replacement_does_not_capture_a_quantified_symbol():
    x, y = Symbol("x"), Symbol("y")
    predicate = Expression.parse("exists(x, x*y>2)")
    with pytest.raises(InvalidArgument, match="rename the bound symbol"):
        predicate.replace_matching(y, becomes=x)
