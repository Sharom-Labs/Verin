"""The size sweeps of `just bench-mathematica`: heavy kernels at growing
sizes, the same input text and the same question on both sides.

Each sweep gives, for a size `n`: the Verin request (see the `sweep`
example of `verin-benchmarks`), Wolfram setup code defining the inputs
(not measured), the measured Wolfram body, and how the answers are
compared (`check`, see `mathematica_checks.py`).
"""

from fractions import Fraction
from functools import partial
from math import gcd
from random import Random as PythonRandom

from mathematica_inputs import (
    Random, cyclic, katsura, multiply, point, polynomial_matrix, random_dense,
    rational_matrix, swinnerton_dyer, symbolic_matrix, univariate, wolfram,
    wolfram_matrix, wolfram_name,
)

from mathematica_extended_algebra import EXTENDED_ALGEBRA_SWEEPS
from mathematica_matrix_sweeps import MATRIX_SWEEPS
from mathematica_real_matrix_sweeps import REAL_MATRIX_SWEEPS
from mathematica_simplify_ladders import SIMPLIFY_SWEEPS

XYZ = point(["x", "y", "z", "t", "u"])


def _set(name: str, text: str) -> str:
    return f"{name} = {_wolfram_call_syntax(wolfram(text))};"


def expand_dense(n):
    source = f"(x + y + z + 1)**{n}"
    return dict(
        verin={"operation": "expand", "expressions": [source], "print": False, "point": XYZ},
        setup=_set("f", source), body="Expand[f]", check="fingerprint", point=XYZ,
    )


def expand_fateman(n):
    p = f"(1 + x + y + z + t)**{n}"
    return dict(
        verin={"operation": "multiply_expand", "expressions": [p, f"{p} + 1"],
               "expand_inputs": True, "print": False, "point": XYZ},
        setup=_set("p", p) + " p = Expand[p]; q = p + 1;",
        body="Expand[p*q]", check="fingerprint", point=XYZ,
    )


def expand_sparse(n):
    f = f"(1 + x + y + 2*z**2 + 3*t**3 + 5*u**5)**{n}"
    g = f"(1 + u + t + 2*z**2 + 3*y**3 + 5*x**5)**{n}"
    # Integer coordinates avoid building a large intermediate rational sum
    # during the untimed fingerprint check. The measured expansion is unchanged.
    at = dict(zip(("x", "y", "z", "t", "u"), ("11", "17", "23", "31", "43")))
    return dict(
        verin={"operation": "multiply_expand", "expressions": [f, g],
               "expand_inputs": True, "print": False, "point": at},
        setup=_set("f", f) + _set("g", g) + " f = Expand[f]; g = Expand[g];",
        body="Expand[f*g]", check="fingerprint", point=at,
    )


def factor_univariate(n):
    rng = Random(1000 + n)
    product = multiply(multiply(random_dense(rng, n), random_dense(rng, n)), random_dense(rng, n // 2 or 1))
    source = univariate(product)
    return dict(
        verin={"operation": "factor", "expressions": [source]},
        setup=_set("f", source), body="Factor[f]", check="factors", point=XYZ,
    )


def factor_swinnerton_dyer(k):
    source = univariate(swinnerton_dyer(k))
    return dict(
        verin={"operation": "factor", "expressions": [source]},
        setup=_set("f", source), body="Factor[f]", check="factors", point=XYZ,
    )


def factor_multivariate(n):
    source = f"((1 + x + y + z)**{n} + 1)*((1 + x + y + z)**{n} + 2)"
    return dict(
        verin={"operation": "factor", "expressions": [source], "expand_inputs": True},
        setup=_set("f", source) + " f = Expand[f];", body="Factor[f]", check="factors", point=XYZ,
    )


def apart_univariate(n):
    # Split, monic denominators exercise decomposition rather than finding
    # unknown roots. The original expression is the same on both sides.
    denominator = "*".join(f"(x - {k})" for k in range(1, n + 1))
    source = f"(x**2 + 1)/({denominator})"
    return dict(
        verin={"operation": "apart", "expressions": [source], "variables": ["x"]},
        setup=_set("f", source), body="Apart[f, x]", check="partial_fractions",
    )


def gcd_univariate(n):
    rng = Random(2000 + n)
    g, a, b = random_dense(rng, n), random_dense(rng, n), random_dense(rng, n)
    f1, f2 = univariate(multiply(g, a)), univariate(multiply(g, b))
    # Retain the stored sweep's coordinate, without unrelated variables.
    at = {"x": XYZ["x"]}
    return dict(
        verin={"operation": "gcd", "expressions": [f1, f2], "print": False, "point": at},
        setup=_set("f1", f1) + _set("f2", f2), body="PolynomialGCD[f1, f2]",
        check="fingerprint_unit", point=at,
    )


def gcd_multivariate(n):
    g = f"(1 + x + y + z)**{n} + 1"
    f1, f2 = f"({g})*({g} + 1)", f"({g})*({g} + 2)"
    return dict(
        verin={"operation": "gcd", "expressions": [f1, f2], "expand_inputs": True,
               "print": False, "point": XYZ},
        setup=_set("f1", f1) + _set("f2", f2) + " f1 = Expand[f1]; f2 = Expand[f2];",
        body="PolynomialGCD[f1, f2]", check="fingerprint_unit", point=XYZ,
    )


ORDERS = {"graded_reverse_lexicographic": "DegreeReverseLexicographic",
          "lexicographic": "Lexicographic"}


def _groebner(polynomials, variables, order):
    return dict(
        verin={"operation": "groebner_basis", "expressions": polynomials,
               "variables": variables, "order": order},
        setup=f"ps = {{{', '.join(wolfram(p) for p in polynomials)}}}; vs = {{{', '.join(variables)}}};",
        body=f"GroebnerBasis[ps, vs, MonomialOrder -> {ORDERS[order]}]",
        check="groebner", order=ORDERS[order], point=XYZ,
    )


def groebner_cyclic(n):
    return _groebner(*cyclic(n), "graded_reverse_lexicographic")


def groebner_katsura(n):
    return _groebner(*katsura(n), "graded_reverse_lexicographic")


def groebner_katsura_lex(n):
    return _groebner(*katsura(n), "lexicographic")


def _matrix_item(operation, rows, names, body):
    pt = point(names)
    return dict(
        verin={"operation": operation, "matrix": rows, "print": False, "point": pt},
        setup=f"m = {wolfram_matrix(rows)};", body=body, check="fingerprint",
        point={wolfram_name(k): v for k, v in pt.items()},
    )


def determinant_symbolic(n):
    rows = symbolic_matrix(n)
    return _matrix_item("determinant", rows, [e for row in rows for e in row], "Det[m]")


def determinant_polynomial(n):
    return _matrix_item("determinant", polynomial_matrix(Random(3000 + n), n), ["x"], "Det[m]")


def determinant_rational(n):
    return _matrix_item("determinant", rational_matrix(Random(4000 + n), n), [], "Det[m]")


def inverse_rational(n):
    return _matrix_item("inverse", rational_matrix(Random(4000 + n), n), [], "Inverse[m]")


def inverse_polynomial(n):
    return _matrix_item("inverse", polynomial_matrix(Random(3000 + n), n), ["x"], "Inverse[m]")


def dense_exact_square(n, *, gaussian, operation):
    """Strict diagonal dominance ensures every input is invertible."""
    rng = PythonRandom(1729 + n)
    rows = []
    for i in range(n):
        row = []
        for j in range(n):
            a = 12 * n if i == j else rng.randint(-8, 8)
            b = rng.randint(-8, 8)
            if gaussian:
                row.append(f"({a}/7)+({b}/11)*I")
            else:
                q = 7 if i == j else rng.randrange(13, 257)
                row.append(f"{a}/{q}")
        rows.append(row)
    inverse = operation == "inverse"
    return dict(
        verin={"operation": operation, "matrix": rows},
        setup=f"m = {wolfram_matrix(rows)};", body="Inverse[m]" if inverse else "Det[m]",
        check="exact_inverse" if inverse else "exact_determinant",
    )


def _integrate(source):
    return dict(
        verin={"operation": "integrate", "expressions": [source], "variables": ["x"]},
        setup=_set("f", source), body="Integrate[f, x]", check="antiderivative", point=XYZ,
    )


def integrate_partial_fractions(n):
    denominator = [1]
    for i in range(1, n + 1):
        denominator = multiply(denominator, [-i, 1])
    numerator = random_dense(Random(5000 + n), n - 1)
    return _integrate(f"({univariate(numerator)})/({univariate(denominator)})")


def integrate_hermite(n):
    return _integrate(f"(x**{2 * n - 1} + 1)/(x**2 + 1)**{n}")


def integrate_polynomial_exponential(n):
    return _integrate(f"x**{n}*exp(x)")


def integrate_logarithm_power(n):
    return dict(_integrate(f"log(x)**{n}"), check="antiderivative_log_power")


def solve_circles(n):
    equations, unknowns = [], []
    for i in range(n):
        equations += [f"x{i}**2 + y{i}**2 - 1", f"x{i} + y{i} - 2"]
        unknowns += [f"x{i}", f"y{i}"]
    return dict(
        verin={"operation": "solve", "expressions": equations, "variables": unknowns},
        setup=f"eqs = {{{', '.join(wolfram(e) + ' == 0' for e in equations)}}}; vs = {{{', '.join(unknowns)}}};",
        body="Solve[eqs, vs]", check="solutions", point=XYZ,
    )


def solve_katsura(n):
    polynomials, variables = katsura(n)
    item = solve_circles(0)
    item["verin"] = {"operation": "solve", "expressions": polynomials, "variables": variables}
    item["setup"] = (f"eqs = {{{', '.join(wolfram(p) + ' == 0' for p in polynomials)}}}; "
                     f"vs = {{{', '.join(variables)}}};")
    return item


def _series(source, n):
    return dict(
        verin={"operation": "series", "expressions": [source], "variables": ["x"], "up_to": str(n)},
        setup=_set("f", source), body=f"Series[f, {{x, 0, {n}}}]", check="series", point=XYZ,
    )


def series_exp_sin(n):
    return _series("exp(sin(x))", n)


def series_tan(n):
    return _series("tan(x)", n)


def series_log_quotient(n):
    item = _series("log(1 + x)/(1 - x - x**2)", n)
    item["verin"]["series_cutoff"] = True
    item.update(check="series_exact_cutoff", cutoff=n + 1)
    return item


SWEEPS = {
    **SIMPLIFY_SWEEPS,
    **EXTENDED_ALGEBRA_SWEEPS,
    **MATRIX_SWEEPS,
    **REAL_MATRIX_SWEEPS,
    "determinant_gaussian_dense": (partial(dense_exact_square, gaussian=True, operation="determinant"),
                                   [24, 32, 48], "dense Gaussian-rational determinant"),
    "inverse_gaussian_dense": (partial(dense_exact_square, gaussian=True, operation="inverse"),
                               [24, 32, 48], "dense Gaussian-rational inverse"),
    "determinant_rational_mixed": (partial(dense_exact_square, gaussian=False, operation="determinant"),
                                  [32, 48, 64], "dense mixed-denominator rational determinant"),
    "inverse_rational_mixed": (partial(dense_exact_square, gaussian=False, operation="inverse"),
                              [32, 48, 64], "dense mixed-denominator rational inverse"),
    "expand_dense": (expand_dense, [10, 20, 30, 40, 60, 80, 100, 120, 160, 200], "expand (x+y+z+1)^n"),
    "expand_fateman": (expand_fateman, [5, 10, 15, 20, 25, 30, 35, 40], "Fateman: p=(1+x+y+z+t)^n expanded; expand p*(p+1)"),
    "expand_sparse": (expand_sparse, [2, 4, 6, 8, 10, 12, 14, 16], "Monagan-Pearce sparse: f=(1+x+y+2z^2+3t^3+5u^5)^n, g=(1+u+t+2z^2+3y^3+5x^5)^n expanded; expand f*g"),
    "factor_univariate": (factor_univariate, [10, 20, 40, 80, 120, 160, 240, 320], "factor a product of three random dense integer polynomials of degrees n, n, n/2"),
    "factor_swinnerton_dyer": (factor_swinnerton_dyer, [2, 3, 4, 5, 6, 7], "factor the Swinnerton-Dyer polynomial S_n (degree 2^n, irreducible)"),
    "factor_multivariate": (factor_multivariate, [2, 3, 4, 5, 6, 8, 10, 12, 14], "factor expand(((1+x+y+z)^n+1)((1+x+y+z)^n+2))"),
    "apart_univariate": (apart_univariate, [8, 16, 32, 64, 96, 128], "apart"),
    "gcd_univariate": (gcd_univariate, [50, 100, 200, 400, 800, 1600, 3200], "gcd(g*a, g*b), g, a, b random dense of degree n"),
    "gcd_multivariate": (gcd_multivariate, [2, 4, 6, 8, 10, 12, 16, 20, 25], "gcd(expand(g(g+1)), expand(g(g+2))), g=(1+x+y+z)^n+1"),
    "groebner_cyclic": (groebner_cyclic, [4, 5, 6, 7], "Groebner basis of cyclic-n, graded reverse lexicographic"),
    "groebner_katsura": (groebner_katsura, [3, 4, 5, 6, 7, 8, 9], "Groebner basis of katsura-n, graded reverse lexicographic"),
    "groebner_katsura_lex": (groebner_katsura_lex, [2, 3, 4, 5, 6], "Groebner basis of katsura-n, lexicographic"),
    "determinant_symbolic": (determinant_symbolic, [3, 4, 5, 6, 7, 8, 9], "det of the generic n x n matrix (n^2 symbols)"),
    "determinant_polynomial": (determinant_polynomial, [5, 10, 20, 40, 60, 80, 120], "det of n x n with entries a + b x (random small integers)"),
    "determinant_rational": (determinant_rational, [10, 20, 40, 80, 120, 160, 240], "det of n x n random rationals p/q (|p| < 100, q < 10)"),
    "inverse_rational": (inverse_rational, [5, 10, 20, 40, 60, 80, 120], "inverse of n x n random rationals"),
    "inverse_polynomial": (inverse_polynomial, [2, 3, 4, 5, 6, 8, 10, 12], "inverse of n x n with entries a + b x"),
    "integrate_partial_fractions": (integrate_partial_fractions, [2, 4, 8, 16, 24, 32, 48, 64], "integrate random numerator / expanded (x-1)...(x-n)"),
    "integrate_hermite": (integrate_hermite, [2, 4, 8, 12, 16, 24, 32], "integrate (x^(2n-1)+1)/(x^2+1)^n"),
    "integrate_polynomial_exponential": (integrate_polynomial_exponential, [5, 10, 20, 40, 80, 160, 320], "integrate x^n exp(x)"),
    "integrate_logarithm_power": (integrate_logarithm_power, [5, 10, 20, 40, 80, 160, 320], "integrate log(x)^n"),
    "solve_circles": (solve_circles, [1, 2, 3, 4, 5, 6], "solve x_i^2+y_i^2=1, x_i+y_i=2 for i < n (2^n solutions)"),
    "solve_katsura": (solve_katsura, [2, 3, 4], "solve katsura-n"),
    "series_exp_sin": (series_exp_sin, [10, 20, 40, 80, 160, 320, 640], "series of exp(sin x) at 0 to x^n"),
    "series_tan": (series_tan, [10, 20, 40, 80, 160, 320, 640], "series of tan x at 0 to x^n"),
    "series_log_quotient": (series_log_quotient, [10, 20, 40, 80, 160, 320, 640], "series of log(1+x)/(1-x-x^2) at 0 to x^n"),
}

# Gruntz's thesis evaluation examples Verin decides (crates/calculus/tests/
# calculus/limit/gruntz.rs), limits at +infinity, by item number.
GRUNTZ = [
    ("8.1", "exp(x)*(exp(1/x - exp(-x)) - exp(1/x))"),
    ("8.2", "exp(x)*(exp(1/x + exp(-x) + exp(-x**2)) - exp(1/x - exp(-exp(x))))"),
    ("8.3", "exp(exp(x - exp(-x))/(1 - 1/x)) - exp(exp(x))"),
    ("8.6", "exp(exp(exp(x))) / exp(exp(exp(x - exp(-exp(x)))))"),
    ("8.7", "exp(exp(exp(x))) / exp(exp(exp(x - exp(-exp(exp(x))))))"),
    ("8.8", "exp(exp(x)) / exp(exp(x - exp(-exp(exp(x)))))"),
    ("8.9", "log(x)**2 * exp(sqrt(log(x))*(log(log(x)))**2 * exp(sqrt(log(log(x))) * (log(log(log(x))))**3)) / sqrt(x)"),
    ("8.10", "(x*log(x)*(log(x*exp(x) - x**2))**2) / (log(log(x**2 + 2*exp(exp(3*x**3*log(x))))))"),
    ("8.11", "(exp(x*exp(-x)/(exp(-x) + exp(-2*x**2/(x + 1)))) - exp(x))/x"),
    ("8.13", "x/log(x**(log(x**(log(2)/log(x)))))"),
    ("8.15", "exp(exp(5/2*x**(-5/7) + 21/8*x**(6/11) + 2*x**(-8) + 54/17*x**(49/45)))**8 / log(log(-log(4/3*x**(-5/14))))**(7/6)"),
    ("8.16", "(exp(4*x*exp(-x)/(1/exp(x) + 1/exp(2*x**2/(x + 1)))) - exp(x)) / exp(x)**4"),
    ("8.17", "exp(x*exp(-x)/(exp(-x) + exp(-2*x**2/(x + 1))))/exp(x)"),
    ("8.19", "log(x)*(log(log(x) + log(log(x))) - log(log(x))) / (log(log(x) + log(log(log(x)))))"),
    ("8.20", "exp((log(log(x + exp(log(x)*log(log(x)))))) / (log(log(log(exp(x) + x + log(x))))))"),
    ("another", "exp(exp(exp(x + exp(-x)))) / exp(exp(x))"),
]

WOLFRAM_FUNCTIONS = {"exp(": "Exp[", "log(": "Log[", "sqrt(": "Sqrt[", "sin(": "Sin[",
                     "cos(": "Cos[", "tan(": "Tan["}


def _wolfram_call_syntax(text: str) -> str:
    """Rewrites `f(...)` calls of exp, log, and sqrt as `F[...]`."""
    out, stack, i = [], [], 0
    while i < len(text):
        for name, head in WOLFRAM_FUNCTIONS.items():
            if text.startswith(name, i) and (i == 0 or not text[i - 1].isalnum()):
                out.append(head)
                stack.append("]")
                i += len(name)
                break
        else:
            ch = text[i]
            if ch == "(":
                stack.append(")")
            if ch == ")":
                ch = stack.pop()
            out.append(ch)
            i += 1
    return "".join(out).replace("**", "^")


def limit_gruntz(index):
    _, source = GRUNTZ[index]
    return dict(
        verin={"operation": "limit", "expressions": [source], "variables": ["x"], "to": "infinity"},
        setup=f"f = {_wolfram_call_syntax(source)};", body="Limit[f, x -> Infinity]",
        check="equal", point=XYZ,
    )


def overhead_expand(count):
    return dict(
        verin={"operation": "small_calls", "count": count},
        setup="", body=f"Module[{{last}}, Do[last = Expand[(x + k)*(y + k)], {{k, {count}}}]; last]",
        check="equal", point=XYZ,
    )


def overhead_cancel(count):
    return dict(
        verin={"operation": "small_calls", "count": count, "cancel": True},
        setup="", body=f"Module[{{last}}, Do[last = Cancel[(x^2 - k^2)/(x - k)], {{k, {count}}}]; last]",
        check="equal", point=XYZ,
    )


SWEEPS.update({
    "limit_gruntz": (limit_gruntz, list(range(len(GRUNTZ))), "Gruntz thesis limits at +infinity (n = item index)"),
    "overhead_expand": (overhead_expand, [1000, 10000, 100000], "loop: expand((x+k)(y+k)) for k = 1..n"),
    "overhead_cancel": (overhead_cancel, [1000, 10000, 100000], "loop: cancel((x^2-k^2)/(x-k)) for k = 1..n"),
})


def _limit_size(source, endpoint="0"):
    return dict(
        verin={"operation": "limit", "expressions": [source], "variables": ["x"], "to": endpoint},
        setup=_set("f", source), body=f"Limit[f, x -> {'Infinity' if endpoint == 'infinity' else endpoint}]",
        check="equal",
    )


def limit_exponential_remainder(n):
    """Remove n Taylor terms from exp(x), then divide by x**n."""
    denominator = 1
    terms = []
    for k in range(n):
        denominator *= max(1, k)
        terms.append(f"x**{k}/{denominator}")
    return _limit_size(f"(exp(x) - ({' + '.join(terms)}))/x**{n}")


def limit_binomial_remainder(n):
    coefficient = Fraction(1)
    terms = []
    for k in range(n):
        terms.append(f"({coefficient})*x**{k}")
        coefficient *= (Fraction(1, 2) - k) / (k + 1)
    return _limit_size(f"(sqrt(1 + x) - ({' + '.join(terms)}))/x**{n}")


def limit_radical_sum(n):
    radicals = " + ".join(f"sqrt(x**2 + {i})" for i in range(1, n + 1))
    return _limit_size(f"x*(({radicals}) - {n}*x)", "infinity")


def groebner_cyclic_lex(n):
    return _groebner(*cyclic(n), "lexicographic")


def groebner_parametric_curve(n):
    # Eliminate the parameter of a rational plane curve, retaining the
    # elimination order and all basis elements, not just the implicit equation.
    return _groebner([f"t**{n} + t - x", f"t**{n - 1} + t**2 - y"],
                     ["t", "x", "y"], "lexicographic")


def _solve_fibres(equations, parameter, projection, lift):
    return dict(
        verin={"operation": "solve", "expressions": equations, "variables": ["x", "y"]},
        setup=f"eqs = {{{', '.join(wolfram(e) + ' == 0' for e in equations)}}}; vs = {{x, y}};",
        body="Solve[eqs, vs]", check="solutions",
        solution_graph=(parameter, wolfram(projection), wolfram(lift)),
    )


def solve_projection_lift(n):
    return _solve_fibres([f"x**{n} - x - 1", "y - x**2 - x"],
                         "x", f"x**{n} - x - 1", "x**2 + x")


def solve_quadratic_fibres(n):
    return _solve_fibres([f"x**{n} - x - 1", "y**2 - x"],
                         "y", f"y**{2 * n} - y**2 - 1", "y**2")


SWEEPS.update({
    "limit_exponential_remainder": (limit_exponential_remainder, [4, 8, 16, 32, 48, 64, 96, 144, 216, 324, 486],
                                    "limit of the order-n exponential Taylor remainder at zero"),
    "limit_binomial_remainder": (limit_binomial_remainder, [4, 8, 16, 32, 48, 64, 96, 144, 216, 324, 486],
                                 "limit of the order-n square-root Taylor remainder at zero"),
    "limit_radical_sum": (limit_radical_sum, [4, 8, 16, 32, 48, 64, 96, 144, 216, 324, 486, 729, 1094],
                          "x times a sum of n radical differences at positive infinity"),
    "groebner_cyclic_lex": (groebner_cyclic_lex, [3, 4, 5, 6, 7], "Groebner basis of cyclic-n, lexicographic"),
    "groebner_parametric_curve": (groebner_parametric_curve, [3, 4, 5, 6, 8, 10, 12, 16, 20, 25],
                                  "lexicographic implicitization of a degree-n polynomial plane curve"),
    "solve_projection_lift": (solve_projection_lift, [3, 4, 5, 8, 12, 18, 27, 41, 62, 93, 140, 210],
                              "degree-n algebraic projection with a polynomial lift"),
    "solve_quadratic_fibres": (solve_quadratic_fibres, [3, 4, 5, 8, 12, 18, 27, 41, 62, 93, 140, 210],
                               "two quadratic branches over a degree-n algebraic projection"),
})


SCALING_SWEEPS = dict(SWEEPS)

# Bounds prevent unbounded input/setup growth when no timed call reaches
# the target. Keep the existing small increases on exponential families.
for family, ceiling in {
    "suite_lu_solve": 900,
    "corpus_lu_solve": 800,
    "suite_nullspace": 400,
    "corpus_nullspace": 600,
    "suite_rank": 400,
    "corpus_rank": 600,
    "suite_charpoly": 120,
    "corpus_charpoly": 108,
    "suite_algebraic_eigenvalues": 119,
    "suite_eigenvalues": 120,
    "corpus_eigenvalues": 120,
    "matrix_solve_exact": 864,
    "matrix_rank_exact": 864,
    "matrix_null_space_exact": 324,
    "matrix_spectrum_exact": 122,
    "matrix_charpoly_exact": 182,
    "determinant_gaussian_dense": 548,
    "inverse_gaussian_dense": 243,
    "determinant_rational_mixed": 729,
    "inverse_rational_mixed": 324,
    "determinant_rational": 1215,
    "inverse_rational": 608,
    "determinant_polynomial": 405,
    "gcd_univariate": 24_300,
    "factor_univariate": 1620,
    "integrate_polynomial_exponential": 1620,
    "integrate_logarithm_power": 1620,
    "series_exp_sin": 3240,
    "series_tan": 3240,
    "series_log_quotient": 3240,
    "expand_fateman": 90,
    "factor_multivariate": 33,
    "gcd_multivariate": 85,
    "inverse_polynomial": 28,
    "integrate_partial_fractions": 216,
    "integrate_hermite": 108,
    "overhead_expand": 1_000_000,
    "overhead_cancel": 1_000_000,
    "factor_swinnerton_dyer": 8,
    "solve_katsura": 6,
    "solve_circles": 14,
    "determinant_symbolic": 12,
    "groebner_cyclic": 8,
    "expand_sparse": 24,
}.items():
    run, sizes, title = SWEEPS[family]
    step = gcd(*sizes) if family in REAL_MATRIX_SWEEPS else 1
    sizes = list(sizes)
    while sizes[-1] < ceiling:
        following = (sizes[-1] + 1 if family in {"factor_swinnerton_dyer", "solve_katsura", "solve_circles",
                                               "determinant_symbolic", "groebner_cyclic"}
                     else ((3 * sizes[-1] + 2 * step - 1) // (2 * step)) * step)
        sizes.append(min(ceiling, following))
    SCALING_SWEEPS[family] = (run, sizes, title)
