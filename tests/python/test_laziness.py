"""A deferred value must be interchangeable with its eager result."""

from inspect import signature

import pytest

from verin import (
    Expression, Integer, InvalidArgument, LazyExpression, Matrix, Rational, RowReduction,
    ShapeMismatch, SingularMatrix, Solution, Symbol, Workspace, gcd, infinity,
    exp, load, pseudo_remainder, resultant,
)


# Each bounded lazy form is exercised with two exact inputs. The operations
# that defer by default use independently constructed answers.
@pytest.mark.parametrize("n", [2, 3])
@pytest.mark.parametrize("operation", [
    "expand", "factor", "cancel", "together", "gcd", "discriminant", "reduce",
    "pseudo_remainder", "resultant", "assume", "derivative", "jacobian",
    "series_expansion", "limit", "integrate", "replace_matching", "substitute",
    "substitute_exact", "simplify", "solve", "linear_solve", "row_reduce",
    "characteristic_polynomial", "echelon_form", "determinant", "inverse",
    "matrix_power", "cofactor_matrix", "adjugate", "exp",
])
def test_deferred_operations_are_observationally_equivalent(tmp_path, operation, n):
    """A pending result can replace the eager value in output, keys and saves."""
    with Workspace() as workspace:
        x = Symbol("x")
        polynomial = x**2 - n**2
        matrix = Matrix([[n, 0], [0, 1]])
        default = {
            "expand": lambda: x**2 + 2*n*x + n*n,
            "determinant": lambda: Integer(n),
            "inverse": lambda: Matrix([[Rational(1, n), 0], [0, 1]]),
            "matrix_power": lambda: Matrix([[n**3, 0], [0, 1]]),
            "cofactor_matrix": lambda: Matrix([[1, 0], [0, n]]),
            "adjugate": lambda: Matrix([[1, 0], [0, n]]),
            "exp": lambda: Matrix([[1, n], [0, 1]]),
        }
        obj, args, kwargs = {
            "expand": ((x + n)**2, (), {}),
            "cancel": (polynomial / (x - n), (), {}),
            "together": (1 / x + 1 / (x + n), (), {}),
            "discriminant": (polynomial, (x,), {}),
            "reduce": (polynomial + x, ([x - n], [x]), {}),
            "assume": (x, (x.equal_to(n),), {"refine": True}),
            "derivative": (polynomial, (x,), {}),
            "jacobian": (Matrix([[polynomial], [x + n]]), ([x],), {}),
            "series_expansion": (polynomial, (x,), {"up_to": n}),
            "limit": (polynomial, (x,), {"to": n}),
            "integrate": (polynomial, (x,), {}),
            "replace_matching": (polynomial, (x,), {"becomes": n}),
            "substitute": (polynomial, ({x: n},), {}),
            "substitute_exact": (polynomial, ({x**2: x + n},), {}),
            "simplify": (polynomial / (x - n), (), {}),
            "solve": (polynomial, (x,), {}),
            "linear_solve": (matrix, (Matrix([[1], [n]]),), {}),
            "row_reduce": (matrix, (), {}),
            "characteristic_polynomial": (matrix, (x,), {}),
            "echelon_form": (matrix, (), {}),
            "matrix_power": (matrix, (3,), {}),
            "exp": (Matrix([[0, n], [0, 0]]), (), {}),
        }.get(operation, (matrix if operation in default else polynomial, (), {}))
        free = {"gcd": gcd, "pseudo_remainder": pseudo_remainder, "resultant": resultant}
        if operation == "exp":
            call, args = exp, (obj,)
        elif operation in free:
            call = free[operation]
            args = (polynomial, x - n) if operation == "gcd" else (polynomial, x - n, x)
        else:
            call = getattr(obj, operation)
        lazy = call.lazy(*args, **kwargs)
        result_class = (
            Matrix if operation in {"inverse", "matrix_power", "adjugate", "cofactor_matrix",
                                    "linear_solve", "echelon_form", "jacobian", "exp"}
            else Solution if operation == "solve" else RowReduction if operation == "row_reduce" else Expression
        )
        assert isinstance(lazy, (Expression,)) and isinstance(lazy, LazyExpression)
        assert isinstance(lazy, result_class)
        assert lazy.is_deferred
        if operation in default:
            eager = default[operation]()
            lazy = call(*args, **kwargs)
            assert isinstance(lazy, LazyExpression) and lazy.is_deferred
        else:
            eager = call(*args, **kwargs)
        assert not eager.is_deferred
        assert str(lazy) == str(eager) and repr(lazy) == repr(eager)
        assert lazy == eager and eager == lazy and hash(lazy) == hash(eager)
        assert not lazy.is_deferred and lazy.evaluate() == eager
        path = tmp_path / "answers.verin"
        workspace.save(path, deferred=lazy, eager=eager, include_cache=False)
        saved = load(path, merge=True)
        assert saved["deferred"] == saved["eager"] == eager
        assert not saved["deferred"].is_deferred


def test_bound_substitution_observes_a_deferred_mapping_value():
    with Workspace():
        x, y = Symbol("x"), Symbol("y")
        substitute = (x + y).substitute
        replacement = ((y + 1)**2).expand()
        assert replacement.is_deferred
        expected = y*y + 3*y + 1
        assert substitute({x: replacement}) == expected
        lazy = substitute.lazy({x: replacement})
        assert lazy.is_deferred
        assert lazy.evaluate() == expected
        # Tooling can still find the public signature on a saved bound method.
        assert "self" not in signature(substitute).parameters
        assert substitute.__doc__


def test_hash_comparison_and_save_each_force_without_prior_printing(tmp_path):
    with Workspace() as workspace:
        x = Symbol("x")
        key = (x + 1).derivative.lazy(x)
        assert {key: "slope"}[Integer(1)] == "slope"
        assert not key.is_deferred
        comparison = (x + 2).derivative.lazy(x)
        assert Integer(1) == comparison and not comparison.is_deferred
        saved = (x + 3).derivative.lazy(x)
        path = tmp_path / "pending.verin"
        workspace.save(path, answer=saved, include_cache=False)
        assert not saved.is_deferred
        assert load(path, merge=True)["answer"] == Integer(1)


def test_default_matrix_power_keeps_shape_without_evaluating():
    a = Matrix([[3, 1], [0, 2]])
    pending = a**4
    assert isinstance(pending, Matrix) and isinstance(pending, LazyExpression)
    assert pending.shape() == [Integer(2), Integer(2)]
    assert pending.is_deferred
    assert pending[0, 1] == Integer(65)
    assert not pending.is_deferred
    assert a**-1 == a.inverse()


@pytest.mark.parametrize("name, args", [
    ("inverse", ()), ("determinant", ()), ("matrix_power", (2,)),
    ("adjugate", ()), ("cofactor_matrix", ()),
])
def test_bad_shapes_raise_when_creating_the_pending_value(name, args):
    with pytest.raises(ShapeMismatch):
        getattr(Matrix([[1, 2]]), name)(*args)


def test_failure_during_forcing_identifies_the_origin_operation():
    pending = Matrix([[1, 2, 3], [2, 4, 6], [0, 1, 1]]).inverse()
    assert pending.is_deferred
    with pytest.raises(SingularMatrix, match="deferred `inverse`"):
        pending.evaluate()


def test_a_bounded_query_on_an_explicitly_lazy_unbounded_series():
    x = Symbol("x")
    series = Expression.parse("exp(x)").series_expansion.lazy(x, up_to=infinity)
    assert series.is_deferred
    assert series.coefficient_of(x**3) == Rational(1, 6)
    assert series.is_deferred
    with pytest.raises(InvalidArgument, match="up_to"):
        series.evaluate()


def test_chaining_falls_back_to_observing_a_lazy_operand():
    x = Symbol("x")
    p = ((x + 1)**2).expand.lazy()
    assert p.factor() == (x + 1)**2 and not p.is_deferred


@pytest.mark.parametrize("form", ["bound", "bound_lazy", "unbound", "unbound_lazy"])
def test_observing_a_lazy_operation_honors_its_budget(form):
    from datetime import timedelta

    from verin import LazyExpression, Symbol

    expression = (Symbol("x") + 1) ** 3
    unbound = form.startswith("unbound")
    expand = Expression.expand if unbound else expression.expand
    call = expand.lazy if form.endswith("lazy") else expand
    args = (expression,) if unbound else ()
    assert list(signature(call).parameters) == (["self", "budget"] if unbound else ["budget"])
    assert "products" in call.__doc__
    lazy = call(*args, budget=timedelta(0))
    assert isinstance(lazy, LazyExpression)
    partial = lazy.evaluate()
    assert not partial.is_complete()
    assert [part.reason for part in partial.incomplete_parts()] == ["time_limit"]
    assert expression.expand(budget=timedelta(seconds=1)).evaluate() == expression.expand().evaluate()


@pytest.mark.slow
def test_lazy_step_iteration_pauses_and_can_replay_after_evaluation():
    from verin import Step

    with Workspace() as workspace:
        x = Symbol("step_x")
        pending = ((x + 2)**3).expand.lazy()
        iterator = iter(pending)
        assert pending.is_deferred
        first = next(iterator)
        assert isinstance(first, Step) and pending.is_deferred
        with pytest.raises(InvalidArgument, match="stepped computation"):
            workspace.restart()
        steps = [first, *iterator]
        expected = x**3 + 6*x**2 + 12*x + 8
        assert steps[-1].after == expected
        assert not pending.is_deferred and pending.evaluate() == expected
        assert pending.describe()[-1].after == expected
        assert isinstance(expected.describe(), str)


@pytest.mark.slow
def test_abandoned_step_iterator_releases_the_workspace():
    import gc

    with Workspace() as workspace:
        x = Symbol("abandoned_step_x")
        pending = ((x + 2)**3).expand.lazy()
        iterator = iter(pending)
        assert next(iterator)
        del iterator
        gc.collect()
        workspace.restart()


@pytest.mark.slow
def test_unbounded_lazy_describe_requires_a_stop():
    x = Symbol("describe_series_x")
    series = (1 / (1 - x)).series_expansion.lazy(x)
    with pytest.raises(InvalidArgument, match="up_to"):
        series.describe()


@pytest.mark.parametrize("n", [1, 2, 5])
def test_differentiate_a_pending_antiderivative_without_integrating(n):
    x = Symbol("integral_shortcut_x")
    f = x**n + 3*x + 1
    pending = f.integrate.lazy(x)
    assert pending.derivative(x) == f
    assert pending.is_deferred
    assert pending.evaluate().derivative(x) == f
