"""Solutions from Python: the accessors of `Solution` and `Case`. The
solving itself is tested in Rust (crates/solving)."""

import pytest

from verin import Case, Expression, FiniteSet, ImageSet, InvalidArgument, Integer, Reals, Solution, Symbol

x, y, a, b = Symbol("x"), Symbol("y"), Symbol("a"), Symbol("b")
I = Integer


def test_a_finite_solution_is_a_sequence():
    sol = (x**2 - 4).solve(x)
    assert isinstance(sol, Solution)
    assert isinstance(sol.solution_set, FiniteSet)
    assert list(sol) == [I(-2), I(2)]
    lo, hi = sol
    assert (lo, hi) == (I(-2), I(2))
    assert len(sol) == 2 and sol[1] == I(2)
    assert sol.is_finite is True and sol.is_complete
    with pytest.raises(InvalidArgument, match="2 solutions"):
        sol.solution


def test_several_unknowns_give_dicts():
    sol = ((a**2 - 1).equal_to(0) & (b - a - 2).equal_to(0)).solve(a, b)
    assert list(sol) == [{a: I(-1), b: I(1)}, {a: I(1), b: I(3)}]
    assert ((x + y).equal_to(3) & (x - y).equal_to(1)).solve(x, y).solution == {x: I(2), y: I(1)}


def test_a_family_has_free_unknowns_and_a_general_solution():
    sol = (a * x + b - 3 * x - 5).solve(a, b)
    assert sol.free_unknowns == (a,)
    assert sol.general_solution == {b: 5 + 3 * x - a * x}
    assert sol.is_finite is False
    with pytest.raises(InvalidArgument, match="infinite"):
        list(sol)


def test_introduced_symbols_range_over_a_family():
    sol = Expression.parse("sin(x)").solve(x)
    [n] = sol.introduced_symbols
    assert sol.free_unknowns == ()
    assert str(sol.general_solution) == f"{n}·π"



def test_distinct_introduced_symbols_have_distinct_printed_suffixes():
    import re
    from verin import sin, cos

    parametric_zero = sin(y).equal_to(0).solve(y).general_solution
    solution = (cos(x) - parametric_zero).equal_to(0).solve(x)
    for text in (str(solution), solution.solution_set.to_latex()):
        assert len(set(re.findall(r"_(\d+)", text))) == 2

def test_cases_cover_every_parameter_value():
    sol = (a * x - 1).solve(x)
    first, second = sol.cases
    assert isinstance(first, Case)
    assert str(first.condition) == "a ≠ 0" and list(first) == [1 / a]
    assert str(second.condition) == "a = 0" and list(second) == []
    assert sol.when(a.not_equal_to(0)).cases[0].solution == 1 / a
    with pytest.raises(InvalidArgument, match="cases"):
        list(sol)


def test_definedness_and_unsolved_parts():
    assert str(((x + 1) / y).solve(x).definedness) == "y ≠ 0"
    assert (x**2 - 1).solve(x).definedness == (x**2 - 1).solve(x).definedness
    sol = Expression.parse("x*cos(x) - x^2").solve(x)
    assert not sol.is_complete
    assert sol.is_finite is None


def test_unknowns_default_to_the_one_symbol_and_methods_are_checked():
    assert list((x - 3).solve()) == [Integer(3)]
    with pytest.raises(InvalidArgument):
        (x + y).solve()
    with pytest.raises(ValueError, match="gauss"):
        (x - 1).solve(x, method="guass")


def test_solve_options_restrict_the_problem_not_the_symbol():
    from verin import Reals, PositiveReals, NegativeReals, Interval, SolutionShapeError
    p = x**2 + 1
    assert list(p.solve(x, domain=Reals)) == []
    assert len(p.solve(x)) == 2
    assert (x**2 - 1).solve.lazy(x, domain={x: Interval(0, 2)}).solution == Integer(1)
    z = Symbol("solve_positive", domain=PositiveReals)
    with pytest.raises(InvalidArgument, match="empty intersection"):
        (z-1).solve(z, domain=NegativeReals)
    with pytest.raises(SolutionShapeError):
        list((x+y).solve(x,y))
    with pytest.raises(SolutionShapeError):
        len((y*x-1).solve(x))
    with pytest.raises(ValueError, match="no methods left"):
        (x-1).solve(x, method="gauss", method_exclude="gauss")
    assert not (x**2-1).solve(x,method_exclude=(m for m in ("polynomial","groebner"))).is_complete


def test_identity_is_not_a_parameter_specialization():
    a,b = Symbol("coeff_a"),Symbol("coeff_b")
    p = a/(x-1) + b/(x+1) - 1/(x**2-1)
    matched = p.solve(a,b,for_all=x)
    assert matched.explicit() == matched
    for k in (-4,0,3):
        assert p.substitute({**matched.solution,x:k}) == Integer(0)
    with pytest.raises(InvalidArgument, match="distinct"):
        p.solve(a,b,for_all=a)
    assert not (x**2-2).solve(x,modulus=7).is_complete
    with pytest.raises(InvalidArgument, match="function"):
        x.solve(x,given={x:1})


def test_positive_dimensional_basis_keeps_the_free_coordinate():
    z = Symbol("graph_z")
    system = (x**2).equal_to(y) & (y**2).equal_to(z)
    sol = system.solve(x,y,z,method="groebner")
    assert sol.is_complete and not sol.is_finite
    assert sol.free_unknowns == (x,)
    for n in (-3,0,2):
        vals = {v: e.substitute({x:n}) for v,e in sol.general_solution.items()}
        assert vals[y] == Integer(n*n) and vals[z] == vals[y]**2


@pytest.mark.parametrize('initial', [-2, 0, 3])
def test_separation_preserves_initial_data_and_the_zero_solution(initial):
    from verin import Function
    f = Function('solve_ode')
    eq = f(x).derivative(x).equal_to(x*f(x))
    sol = eq.solve(f, method='separable', given={f(1):initial})
    g = sol.explicit().solution
    assert g(1) == Integer(initial)
    assert g(x).derivative(x) == x*g(x)


def test_function_families_and_region_checks():
    from verin import Function, Interval
    f = Function('solve_ode')
    eq = f(x).derivative(x).equal_to(f(x))
    family = eq.solve(f, method='separable')
    assert not family.is_finite
    assert family.general_solution(0) == family.introduced_symbols[0]
    with pytest.raises(InvalidArgument, match='initial point'):
        eq.solve(f, given={f(0): 1}, over={x:Interval(1,2)})
    assert not f(x).derivative(x).equal_to(-x/f(x)).solve(f,method='separable').is_complete


def test_sign_cells_keep_closed_ends_but_exclude_the_hole():
    from verin import Reals

    t = Symbol('sign_t', domain=Reals)
    sol = ((t**2 <= 1) & t.not_equal_to(0)).solve(t)
    assert sol.is_complete and not sol.is_finite
    for n in range(-2, 3):
        hits = [u.allows(u.equal_to(n)) for u in sol.introduced_symbols]
        assert None not in hits and sum(hits) == int(n**2 <= 1 and n != 0)
    assert (t**2 <= 0).solve(t).solution == I(0)
    assert not list((t**2 < 0).solve(t))


@pytest.mark.parametrize('n', range(-2, 3))
def test_restricted_cases_partition_parameter_space_and_substitute_back(n):
    from verin import Reals

    p = Symbol('threshold', domain=Reals)
    eq = (x**2).equal_to(1) & (x >= p) & x.not_equal_to(-p)
    sol = eq.solve(x, domain=Reals)
    [active] = [c for c in sol.cases if c.condition.substitute({p:n}).always()]
    assert set(active) == {I(v) for v in (-1, 1) if v >= n and v != -n}
    for v in active:
        assert eq.substitute({x:v, p:n}).always()


def test_exclusions_apply_to_automatic_substitution_too():
    algebraic = ('gauss', 'lu', 'polynomial', 'groebner', 'resultant', 'inverse')
    assert not (x - y).solve(x, y, method_exclude=algebraic).is_complete
    with pytest.raises(ValueError, match='no methods left'):
        (x - y).solve(x, y, method_exclude=(*algebraic, 'separable'))


def test_cancellation_does_not_turn_the_identity_variable_into_a_parameter():
    sol = (a - x/x).solve(a, for_all=x)
    assert sol.solution == I(1)
    assert sol.definedness.always() is True


def test_radical_projection_checks_the_original_branch_and_requested_domain():
    from verin import Interval

    eq = Expression.parse("sqrt(x) = x - 2")
    assert eq.solve(x).solution == I(4)
    assert list(eq.solve(x, domain=Interval(0, 3))) == []


def test_radical_conjunction_preserves_an_undecided_parameter_equation():
    first = Expression.parse("sqrt(x) = x - 2")
    restricted = first & Expression.parse("sqrt(x + a) = 3")
    residual = restricted.solve(x)
    assert not residual.is_complete
    assert a in residual.solution_set.free_symbols()
    assert restricted.substitute({a: 5}).solve(x).solution == I(4)
    assert list(restricted.substitute({a: 12}).solve(x)) == []


def test_irrational_sign_chart_can_leave_a_single_closed_endpoint():
    from verin import Reals

    t = Symbol("sign_root", domain=Reals)
    eq = (t**2 <= 2) & (2*t**2 >= 4) & (t > 0)
    assert eq.solve(t).solution == Expression.parse("sqrt(2)")


def test_integer_linear_solver_introduces_a_lattice_parameter():
    from verin import Integers

    linear = 4*x + 6*y
    eq = linear.equal_to(2)
    sol = eq.solve(x, y, domain={x: Integers, y: Integers})
    assert sol.is_complete and not sol.is_finite
    [n] = sol.introduced_symbols
    family = sol.general_solution
    members = [tuple(family[v].substitute({n: k}) for v in (x, y)) for k in range(-2, 3)]
    for xx, yy in members:
        assert (4*xx + 6*yy) == I(2)
    assert (I(-1), I(1)) in members


def test_binary_quadratic_over_integers_returns_only_integer_points():
    from verin import Integers

    sol = (x**2 + y**2).equal_to(1).solve(x, y, domain={x: Integers, y: Integers})
    assert set((pair[x], pair[y]) for pair in sol) == {
        (I(1), I(0)), (I(-1), I(0)), (I(0), I(1)), (I(0), I(-1)),
    }


def test_pell_families_use_an_introduced_integer_index():
    from verin import Integers

    sol = (x**2 - 2*y**2).equal_to(1).solve(x, y, domain={x: Integers, y: Integers})
    assert sol.is_complete and not sol.is_finite
    [n] = sol.introduced_symbols
    assert Expression.parse("x ∈ Integers").substitute({x: n}).always() is True


def test_linear_congruence_returns_canonical_residues_for_composite_modulus():
    assert set((4*x).equal_to(8).solve(x, modulus=12)) == {I(2), I(5), I(8), I(11)}
    assert list((4*x).equal_to(2).solve(x, modulus=12)) == []


@pytest.mark.parametrize("a,b,c", [(1, 0, 1), (1, 2, -3), (-1, 3, 2)])
@pytest.mark.parametrize("domain", [None, Reals])
def test_rational_curve_covers_every_nonsingular_fibre(a, b, c, domain):
    suffix = "real" if domain is Reals else "complex"
    u = Symbol(f"graph_u_{suffix}", domain=domain)
    v = Symbol(f"graph_v_{suffix}", domain=domain)
    pivot = a * u + b
    form = pivot*v - c
    sol = form.solve(u, v)
    assert sol.is_complete and sol.is_finite is False
    image = sol.solution_set
    assert isinstance(image, ImageSet)
    assert image == ImageSet((u, c / pivot), u, where=pivot.not_equal_to(0))
    ordinate = sol.general_solution[v]
    for point in (-4, -2, 0, 2, 3, 5):
        fibre = form.substitute({u: point}).solve(v)
        if a * point + b == 0:
            assert fibre.is_complete and list(fibre) == []
        else:
            assert ordinate.substitute({u: point}).equal_to(fibre.solution).always() is True


def test_a_curve_without_proved_coverage_stays_unevaluated():
    sol = (y**2 - x**3 + x).solve(x, y)
    assert not sol.is_complete
    assert str(sol.solution_set).startswith("solve(")


def test_curve_restrictions_remain_local_to_the_parameter():
    u = Symbol("restricted_curve_u", domain=Reals)
    v = Symbol("restricted_curve_v", domain=Reals)
    positive = u.greater_than(2)
    restriction = u.not_equal_to(0) & positive
    sol = ((u * v).equal_to(1) & positive).solve(u, v)
    assert sol.is_complete
    assert sol.solution_set == ImageSet((u, 1 / u), u, where=restriction)


@pytest.mark.parametrize("target, branches", [(-1, ()), (0, (0,)), (1, (0,))])
def test_real_lambert_w_solution_branch_counts(target, branches):
    from verin import exp, lambert_w

    w = Symbol("lambert_real", domain=Reals)
    sol = (w * exp(w)).equal_to(target).solve(w)
    assert sol.is_complete
    assert set(sol) == {lambert_w(target, branch=k) for k in branches}


def test_real_lambert_w_solves_on_both_sides_of_its_minimum():
    from fractions import Fraction
    from verin import E, exp, lambert_w

    w = Symbol("lambert_both", domain=Reals)
    a = Fraction(-1, 4)
    sol = (2 * w * exp(w)).equal_to(2 * a).solve(w, method="inverse")
    assert sol.is_complete
    assert set(sol) == {lambert_w(a), lambert_w(a, branch=-1)}
    assert (w * exp(w)).equal_to(-1 / E).solve(w).solution == Integer(-1)
    assert not (x * exp(x)).equal_to(a).solve(x).is_complete


def test_solve_method_list_is_a_selection_not_an_order():
    quadratic = x**2 - 4
    roots = quadratic.solve(x, method=["inverse", "polynomial"])
    assert list(roots) == [Integer(-2), Integer(2)]
    assert quadratic.solve.lazy(x, method=["polynomial", "inverse", "inverse"]).evaluate() == roots
    assert quadratic.solve(x, method=["auto", "gauss"]) == quadratic.solve(x)
    assert not quadratic.solve(x, method=["inverse", "polynomial"], method_exclude="polynomial").is_complete
    with pytest.raises(InvalidArgument, match="at least one"):
        quadratic.solve(x, method=[])
    with pytest.raises(InvalidArgument, match="did you mean.*gauss"):
        quadratic.solve(x, method=["auto", "guass"])
    with pytest.raises(InvalidArgument, match="no methods left"):
        quadratic.solve(x, method=["polynomial", "polynomial"], method_exclude=["polynomial"])


@pytest.mark.parametrize("method", ["gauss", "lu"])
def test_solve_linear_vector_equation_returns_a_vector(method):
    from verin import Matrix, Vector

    q = Symbol("linear_vector_q", domain=Reals**2)
    matrix = Matrix([[1, 1], [0, 1]])
    result = (matrix * q).equal_to(Vector(3, 1)).solve(q, method=method)
    assert result.is_complete
    assert result.solution == Vector(2, 1)


@pytest.mark.parametrize("rhs", [0, 1])
def test_solve_singular_vector_equation_returns_a_family_or_none(rhs):
    from verin import Matrix, Vector

    q = Symbol("singular_vector_q", domain=Reals**2)
    result = (Matrix([[1, 0], [0, 0]]) * q).equal_to(Vector(2, rhs)).solve(q)
    assert result.is_complete
    if rhs == 0:
        [parameter] = result.introduced_symbols
        assert result.general_solution == Vector(2, parameter)
    else:
        assert list(result) == []


def test_solve_vector_equation_keeps_the_zero_parameter_case():
    from verin import Matrix, Vector

    q = Symbol("parameter_vector_q", domain=Reals**1)
    p = Symbol("parameter_vector_p", domain=Reals)
    result = (Matrix([[p]]) * q).equal_to(Vector(1)).solve(q)
    assert result.is_complete
    assert list(result.when(p.equal_to(0))) == []
    assert result.when(p.not_equal_to(0)).solution == Vector(1 / p)


@pytest.mark.parametrize(('equation', 'expected'), [
    ('2^x = 3^(x-1)', 'log(3)/(log(3)-log(2))'),
    ('3*2^x = 96', '5'),
    ('4^x - 3*2^x + 2 = 0', '0,1'),
    ('8^x - 5*4^x + 6*2^x = 0', '1,log(3)/log(2)'),
    ('4^x + 2^x - 2 = 0', '0'),
    ('4^x + 3*2^x + 2 = 0', ''),
    ('(1/4)^x - 3*(1/2)^x + 2 = 0', '-1,0'),
])
def test_positive_real_exponentials_find_all_and_only_positive_substitution_roots(equation, expected):
    equation = Expression.parse(equation)
    sol = equation.solve(x, domain=Reals)
    assert sol.is_complete
    roots = list(sol)
    expected = [Expression.parse(v) for v in expected.split(',') if v]
    assert len(roots) == len(expected)
    from verin import Float

    def numeric_order(expressions):
        return sorted(float(Float(e, bits=53)) for e in expressions)

    assert numeric_order(roots) == pytest.approx(numeric_order(expected), abs=1e-12)


@pytest.mark.parametrize(('a0', 'b0', 'c0', 'd0', 'count'), [
    (1, 2, 1, 2, None),
    (2, 2, 1, 2, 0),
    (0, 2, 0, 3, None),
    (0, 2, 1, 3, 0),
    (1, 2, -1, 3, 0),
    (-1, 2, -1, 3, 1),
])
def test_exponential_solver_keeps_coefficient_and_equal_base_degeneracies(a0, b0, c0, d0, count):
    c, d = Symbol('solve_exponential_c'), Symbol('solve_exponential_d')
    equation = a * b**x - c * d**x
    result = equation.substitute({a: a0, b: b0, c: c0, d: d0}).solve(x, domain=Reals)
    assert result.is_complete
    if count is None:
        assert result.is_finite is False
    else:
        assert len(result) == count


def test_symbolic_exponential_cases_specialize_without_widening_the_domain():
    from verin import PositiveReals

    u = Symbol('exponential_base_u', domain=PositiveReals)
    v = Symbol('exponential_base_v', domain=PositiveReals)
    c = Symbol('exponential_scale_c', domain=Reals)
    d = Symbol('exponential_scale_d', domain=Reals)
    answer = (c * u**x - d * v**x).solve(x, domain=Reals)
    assert answer.is_complete
    for first, second, left, right, expected in [
        (2, 3, 1, 1, FiniteSet(0)),
        (2, 3, -1, -1, FiniteSet(0)),
        (2, 3, 1, -1, FiniteSet()),
        (2, 3, 0, 1, FiniteSet()),
        (2, 3, 1, 0, FiniteSet()),
        (3, 3, 2, 1, FiniteSet()),
    ]:
        assert answer.solution_set.substitute({u: first, v: second, c: left, d: right}) == expected
    specialization = {u: 2, v: 2, c: 1, d: 1}
    [identity] = [case for case in answer.cases
                  if case.condition.substitute(specialization).always() is True]
    assert identity.is_finite is False


def test_exponential_solver_does_not_treat_nonpositive_bases_as_root_free():
    assert not Expression.parse('(-2)^x = 4').solve(x, domain=Reals).is_complete
    base = Symbol('base_without_positivity')
    assert not (base**x - 4).solve(x, domain=Reals).is_complete


@pytest.mark.parametrize(("render", "spelling"), [
    (str, r"_(\d+)"),
    (lambda e: e.to_latex(), r"\\_(\d+)"),
])
def test_distinct_introduced_integers_have_distinct_printed_names(render, spelling):
    import re

    from verin import sin

    x, y = Symbol("first_period"), Symbol("second_period")
    [m] = sin(x).equal_to(0).solve(x).introduced_symbols
    [n] = sin(y).equal_to(0).solve(y).introduced_symbols
    assert m != n
    assert len(set(re.findall(spelling, render(m - n)))) == 2
    assert eval(repr(m - n)) == m - n


def test_solve_resolves_a_closed_coefficient_before_expanding_its_powers():
    zero = Expression.parse("log(35)-log(5)-log(7)")
    assert ((1 + zero**2) * x - 2).solve(x).solution == 2
    assert (zero**2 * x + 1).solve(x).solution_set == FiniteSet()
    assert not (zero**2).solve(x).is_finite


def test_solve_rejects_an_undecided_closed_residual_instead_of_returning_cases():
    from verin import PrecisionNotReached

    residual = Expression.parse("log(2^4096)-4096*log(2)")
    with pytest.raises(PrecisionNotReached, match="closed constant is zero"):
        residual.solve(x)
