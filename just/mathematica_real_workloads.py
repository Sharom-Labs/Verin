"""Named input fixtures for the series, limits, solving and Gröbner screen.

The source field identifies the original example. A Verin series order is
inclusive, one lower than a Python suite's exclusive order. All solves
are over the complex numbers and compare complete finite solution sets.
"""

from mathematica_verin import to_wolfram

SERIES_TESTS = "SymPy series/tests/test_series.py"
LIMIT_TESTS = "SymPy series/tests/test_gruntz.py"
SOLVE_TESTS = "SymPy solvers/tests/test_polysys.py"
GROEBNER_TESTS = "SymPy polys/tests/test_polytools.py"
CORPUS = "Verin regression corpus"


def case(name, source, operation, expressions, variables, **options):
    return dict(name=name, source=source, operation=operation,
                expressions=expressions, variables=variables, **options)


def series(name, source, expression, order, at="0"):
    return case(name, source, "series", [expression], ["x"], up_to=str(order), at=at)


def limit(name, source, expression, target="infinity", side="both"):
    return case(name, source, "limit", [expression], ["x"], to=target, side=side)


def solve(name, source, equations, variables):
    return case(name, source, "solve", equations, variables.split())


def basis(name, source, equations, variables, order="lexicographic"):
    return case(name, source, "groebner_basis", equations, variables.split(), order=order)


def coloring(name, contradictory):
    vertices = [f"x{i}" for i in range(1, 13)]
    edges = [(1, 2), (2, 3), (1, 4), (1, 6), (1, 12), (2, 5), (2, 7), (3, 8), (3, 10),
             (4, 11), (4, 9), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11),
             (11, 12), (5, 12), (5, 9), (6, 10), (7, 11), (8, 12)]
    if contradictory:
        edges.append((3, 4))
    constraints = [f"{v}^3-1" for v in vertices]
    constraints += [f"x{i}^2+x{i}*x{j}+x{j}^2" for i, j in edges]
    return basis(name, "SymPy polys/tests/test_groebnertools.py::test_benchmark_coloring",
                 constraints, " ".join(vertices))


CASES = (
    series("exponential-of-cosine", f"{SERIES_TESTS}::test_exp2", "exp(cos(x))", 5),
    series("cosine-at-one", f"{SERIES_TESTS}::test_issue_5223", "cos(x)", 5, "1"),
    series("reciprocal-lower-powers", f"{SERIES_TESTS}::test_issue_10761", "1/(x^(-2)+x^(-3))", 5),
    series("eighth-root-rational", f"{SERIES_TESTS}::test_issue_12578", "(1-1/(x/2-1/(2*x))^4)^(1/8)", 16),
    series("sparse-sine-pole", f"{SERIES_TESTS}::test_issue_14037", "sin(x^50)/x^51", -1),
    series("laurent-cosecant", f"{CORPUS}: calculus/series/functions.rs::laurent_series", "1/sin(x)", 3),
    series("logarithm-of-cosine", f"{CORPUS}: calculus/series/functions.rs::compositions", "log(cos(x))", 4),
    series("sine-of-sine", f"{CORPUS}: calculus/series/functions.rs::compositions", "sin(sin(x))", 3),
    series("logarithm-of-cosine-160", f"{CORPUS}: calculus/series/functions.rs::compositions (raised order)",
           "log(cos(x))", 160),
    series("eighth-root-rational-160", f"{SERIES_TESTS}::test_issue_12578 (raised order)",
           "(1-1/(x/2-1/(2*x))^4)^(1/8)", 160),
    limit("gruntz-8-4", f"{LIMIT_TESTS}::test_gruntz_evaluation_slow",
          "exp(exp(exp(x)/(1-1/x)))-exp(exp(exp(x)/(1-1/x-log(x)^(-log(x)))))"),
    limit("gruntz-8-18", f"{LIMIT_TESTS}::test_gruntz_evaluation_slow",
          "exp(exp(-x/(1+exp(-x))))*exp(-x/(1+exp(-x/(1+exp(-x)))))*"
          "exp(exp(-x+exp(-x/(1+exp(-x)))))/exp(-x/(1+exp(-x)))^2-exp(x)+x"),
    limit("gruntz-sine-perturbation", f"{LIMIT_TESTS}::test_gruntz_eval_special",
          "exp(x)*(sin(1/x+exp(-x))-sin(1/x+exp(-x^2)))"),
    limit("gruntz-exponential-sine", f"{LIMIT_TESTS}::test_gruntz_eval_special",
          "exp(exp(x))*(exp(sin(1/x+exp(-exp(x))))-exp(sin(1/x)))"),
    limit("logarithm-origin-product", f"{CORPUS}: calculus/limit/values.rs::branch_points_from_the_right",
          "x*log(x)", "0", "right"),
    limit("self-power-at-origin", f"{CORPUS}: calculus/limit/values.rs::branch_points_from_the_right",
          "x^x", "0", "right"),
    limit("essential-singularity", f"{CORPUS}: calculus/limit/values.rs::essential_singularities_one_sided",
          "x^2*exp(1/x)", "0", "right"),
    limit("removable-cosine", f"{CORPUS}: calculus/limit/values.rs::removable_singularities_come_from_the_leading_term",
          "(1-cos(x))/x^2", "0"),
    solve("symmetric-quadrics", f"{SOLVE_TESTS}::test_solve_poly_system",
          ["x^2+y+z-1", "x+y^2+z-1", "x+y+z^2-1"], "x y z"),
    solve("coupled-bilinear", f"{SOLVE_TESTS}::test_solve_poly_system",
          ["x+x*y-3", "y+x*y-4"], "x y"),
    solve("complex-quadratic-fibres", f"{SOLVE_TESTS}::test_solve_generic",
          ["x^2-2*y^2", "y^2-y+1"], "x y"),
    solve("circle-and-line", f"{SOLVE_TESTS}::test_solve_issue_3686",
          ["((x-5)^2+(y-1/2)^2)/250000-1", "x"], "x y"),
    solve("quartic-shape", f"{CORPUS}: solving/groebner.rs::a_system_in_shape_position_gives_root_values",
          ["x^2+y^2-4", "x*y-1"], "x y"),
    solve("quintic-shared-root", f"{CORPUS}: solving/groebner.rs::high_degree_shape_coordinates_share_the_projection_root",
          ["x-y^2", "y^5-y-1"], "x y"),
    solve("independent-polynomials", f"{CORPUS}: solving/blocks.rs::independent_systems_combine_into_tuples",
          ["x^2-1", "y^2-4"], "x y"),
    solve("inconsistent-fibre", f"{CORPUS}: solving/groebner.rs::an_inconsistent_system_has_no_solution",
          ["x*y-1", "x"], "x y"),
    solve("degree-six-linear-lift", f"{CORPUS}: solving/groebner.rs::linear_lifting_does_not_require_a_new_minimal_polynomial",
          ["a+2*b+2*c+2*d-1", "2*(b^2+c^2+d^2)+a^2-a", "2*(c*d+b*c+a*b)+b^2-b",
           "2*(b*d+a*c)+b^2-c"], "a b c d"),
    solve("minimal-polynomial-fibres", "SymPy polys/tests/test_groebnertools.py::_do_test_benchmark_minpoly (solve)",
          ["x^3+x+1", "y^2+y+1", "(x+y)*z-(x^2+y)"], "x y z"),
    basis("eighth-degree-fglm", f"{GROEBNER_TESTS}::test_fglm", [
        "9*x^8+36*x^7-32*x^6-252*x^5-78*x^4+468*x^3+288*x^2-108*x+9",
        "-72*t*x^7-252*t*x^6+192*t*x^5+1260*t*x^4+312*t*x^3-404*t*x^2-576*t*x+108*t"
        "-72*x^7-256*x^6+192*x^5+1280*x^4+312*x^3-576*x+96"], "t x"),
    basis("cyclic-four-lex", f"{GROEBNER_TESTS}::test_fglm",
          ["x+y+z+w", "x*y+x*w+y*z+y*w", "x*y*z+x*y*w+x*z*w+y*z*w", "x*y*z*w-1"], "x y z w"),
    basis("sparse-monomial-relation", f"{GROEBNER_TESTS}::test_groebner",
          ["x^2+1", "y^4*x+x^3", "x*y*z^3"], "x y z", "graded_reverse_lexicographic"),
    basis("positive-dimensional-curve", "SymPy polys/tests/test_groebnertools.py::_do_test_groebner",
          ["-x^2+y", "-x^3+z"], "x y z", "graded_lexicographic"),
    basis("nonmonic-quotient", f"{CORPUS}: polynomials/groebner/known.rs::lexicographic_basis_preserves_nonmonic_relations_in_a_large_quotient",
          ["2*x-w^2", "3*y-x^2", "5*z-y^2", "z^4+z^3+7"], "x y z w"),
    basis("non-shape-quotient", f"{CORPUS}: polynomials/groebner/known.rs::lexicographic_basis_need_not_be_in_shape_position",
          ["x^2+y^2-3", "x^2+2*y^2-5", "z^2+w^2-8", "z^2+2*w^2-13"], "x y z w"),
    basis("mixed-bivariate", f"{CORPUS}: polynomials/groebner/known.rs::mixed_bivariate_constraints_give_the_basis_in_the_requested_order",
          ["x^4-x-1", "x^3*y-1"], "x y", "graded_reverse_lexicographic"),
    basis("rational-nonmonic", f"{CORPUS}: algebra/operations/groebner.rs::bases_in_each_order",
          ["x/2-y/3", "y^2-1"], "x y"),
    basis("minimal-polynomial-lex", "SymPy polys/tests/test_groebnertools.py::_do_test_benchmark_minpoly",
          ["x^3+x+1", "y^2+y+1", "(x+y)*z-(x^2+y)"], "x y z"),
    coloring("graph-coloring-lex", False),
    coloring("graph-coloring-contradiction", True),
)

ORDERS = {"lexicographic": "Lexicographic", "graded_lexicographic": "DegreeLexicographic",
          "graded_reverse_lexicographic": "DegreeReverseLexicographic"}


def build_item(workload):
    request = {key: value for key, value in workload.items() if key not in ("name", "source")}
    operation = request["operation"]
    converted = [to_wolfram(expression) for expression in request["expressions"]]
    variables = [to_wolfram(variable) for variable in request["variables"]]
    item = {"verin": request, "local_symbols": variables}
    if operation == "series":
        item.update(setup=f"f = {converted[0]};", check="series",
                    body=f"Series[f, {{{variables[0]}, {to_wolfram(request['at'])}, {request['up_to']}}}]")
    elif operation == "limit":
        direction = {"right": ', Direction -> "FromAbove"', "left": ', Direction -> "FromBelow"',
                     "both": '' if request["to"] in ("infinity", "-infinity") else ', Direction -> "TwoSided"'}
        item.update(setup=f"f = {converted[0]};", check="equal",
                    body=f"Limit[f, {variables[0]} -> {to_wolfram(request['to'])}{direction[request['side']]}]")
    else:
        variables_text = ", ".join(variables)
        if operation == "solve":
            equations = ", ".join(f"{expression} == 0" for expression in converted)
            item.update(setup=f"vs = {{{variables_text}}}; eqs = {{{equations}}};",
                        body="Solve[eqs, vs, Complexes]", check="solutions")
        elif operation == "groebner_basis":
            order = ORDERS[request["order"]]
            item.update(setup=f"vs = {{{variables_text}}}; ps = {{{', '.join(converted)}}};", order=order,
                        body=f"GroebnerBasis[ps, vs, MonomialOrder -> {order}]", check="groebner")
        else:
            raise ValueError(f"unknown corpus operation {operation!r}")
    return item
