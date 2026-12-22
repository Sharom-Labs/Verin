"""Matched inputs for the wider algebra and finite-sum panel."""

from functools import partial

from mathematica_inputs import Random, random_dense, univariate, wolfram, wolfram_matrix


def gcd_wide(n, *, variables, independent=False):
    # The two cofactors are coprime: their difference is one, or they
    # depend on independent linear forms. Neither engine gets the factors.
    left = " + ".join(variables)
    weights = (1, 2, 3, 5, 7)[:len(variables)]
    right = " + ".join(f"{weight}*{v}" for weight, v in zip(weights, variables, strict=True))
    g = f"(1 + {left})**{n} + 1"
    a = f"(2 + {right})**{n} + 2"
    if independent:
        other = " + ".join(f"{weight**2}*{v}" for weight, v in zip(weights, variables, strict=True))
        b = f"(3 + {other})**{n} - 3"
    else:
        b = f"{a} + 1"
    return dict(
        verin={"operation": "gcd", "expressions": [f"({g})*({a})", f"({g})*({b})"],
               "expand_inputs": True},
        setup=f"g = Expand[{wolfram(g)}]; f1 = Expand[g*({wolfram(a)})]; f2 = Expand[g*({wolfram(b)})];",
        body="PolynomialGCD[f1, f2]", check="planted_polynomial_gcd",
        leading_monomial=(variables[0], n),
    )


def _sum(term, upper):
    return dict(
        verin={"operation": "sum", "expressions": [term], "variables": ["k"],
               "lower": "1", "upper": str(upper)},
        setup=f"f = {wolfram(term)};", body=f"Sum[f, {{k, 1, {upper}}}]", check="exact_rational_value",
    )


def sum_polynomial_degree(n, *, variant=0):
    # The scaling ladder holds the endpoint fixed. A nonzero variant
    # changes both input and answer for same-degree cache controls.
    coefficient = f"{variant + 1}*" if variant else ""
    return _sum(f"k**{n} + {coefficient}k**{n // 2} + 1", 4_294_967_311 + variant)


def sum_rational_interval(n):
    # No poles on the range and no rational telescoping by integer shifts.
    return _sum("1/(k**2 + 1)", n)


def series_laurent_quotient(n):
    return dict(
        verin={"operation": "series", "expressions": ["exp(x)/sin(x)"],
               "variables": ["x"], "up_to": str(n), "series_cutoff": True},
        setup="f = Exp[x]/Sin[x];", body=f"Series[f, {{x, 0, {n}}}]",
        check="series_exact_cutoff", cutoff=n + 1,
    )


def _polynomial(rng, degree, *, parameter=False):
    constant = univariate(random_dense(rng, degree, bound=12))
    if not parameter:
        return constant
    linear = univariate(random_dense(rng, degree - 1, bound=12))
    return f"({constant}) + y*({linear})"


def eliminant(n, *, operation, parameter):
    rng = Random(8311 + n)
    f = _polynomial(rng, n, parameter=parameter)
    g = _polynomial(rng, n - 1, parameter=parameter) if operation == "resultant" else None
    setup = f"f = {wolfram(f)};"
    if g is not None:
        setup += f" g = {wolfram(g)};"
    return dict(
        verin={"operation": operation, "expressions": [f] if g is None else [f, g],
               "variables": ["x"], "expand_inputs": True},
        setup=setup + " f = Expand[f];" + (" g = Expand[g];" if g is not None else ""),
        body="Discriminant[f,x]" if g is None else "Resultant[f,g,x]",
        check="exact_polynomial_value" if parameter else "exact_rational_value",
    )


def linear_solve_polynomial(n):
    rng = Random(1327 + n)
    # At x=0 this is strictly diagonally dominant, proving the matrix
    # is invertible over Q(x) without relying on either solver's pivots.
    m = [[univariate([12*n if i == j else rng.integer(-8, 8),
                      rng.integer(-8, 8), rng.integer(-8, 8)])
          for j in range(n)] for i in range(n)]
    b = [[univariate([rng.integer(-8, 8), rng.integer(-8, 8)])] for _ in range(n)]
    return dict(verin={"operation": "linear_solve", "matrix": m, "right_side": b,
                       "solution_conditions": True},
                setup=f"m = {wolfram_matrix(m)}; b = {wolfram_matrix(b)};",
                body="LinearSolve[m,b]", check="exact_polynomial_linear_solve")


def factor_quadratic_extension(n):
    # Distinct roots i +/- Sqrt[2]; their rational conjugate pairs are
    # not the requested factorization over Q(Sqrt[2]).
    f = "*".join(f"((x - {i})**2 - 2)" for i in range(1, n + 1))
    return dict(verin={"operation": "factor", "expressions": [f], "expand_inputs": True},
                setup=f"f = Expand[{wolfram(f)}];", body="Factor[f, Extension -> Sqrt[2]]",
                check="quadratic_extension_factors", factor_count=2*n)


EXTENDED_ALGEBRA_SWEEPS = {
    "resultant_integer": (partial(eliminant, operation="resultant", parameter=False),
                          [16, 64, 128, 256, 512, 1024], "resultant of dense integer polynomials"),
    "discriminant_integer": (partial(eliminant, operation="discriminant", parameter=False),
                             [16, 64, 128, 256, 512, 1024], "discriminant of a dense integer polynomial"),
    "resultant_polynomial": (partial(eliminant, operation="resultant", parameter=True),
                             [4, 8, 16, 24, 32, 48], "resultant with coefficients in Z[y]"),
    "discriminant_polynomial": (partial(eliminant, operation="discriminant", parameter=True),
                                [4, 8, 16, 24, 32, 40], "discriminant with coefficients in Z[y]"),
    "linear_solve_polynomial": (linear_solve_polynomial, [3, 5, 8, 12, 16, 24, 32],
                                "dense exact solve with quadratic polynomial entries"),
    "factor_quadratic_extension": (factor_quadratic_extension, [2, 8, 16, 32, 64],
                                   "coverage control: factoring over Q(Sqrt[2])"),
    "gcd_four_variables": (partial(gcd_wide, variables=("x", "y", "z", "t")),
                           [6, 8, 10, 11, 12], "GCD of two expanded dense four-variable products"),
    "gcd_five_variables": (partial(gcd_wide, variables=("x", "y", "z", "t", "u")),
                           [4, 5, 6, 7, 8], "GCD of two expanded dense five-variable products"),
    "gcd_five_variables_independent": (partial(gcd_wide, variables=("x", "y", "z", "t", "u"),
                                               independent=True),
                                       [4, 5, 6, 7, 8], "dense five-variable GCD with independent cofactors"),
    "sum_polynomial_degree": (sum_polynomial_degree, [8, 16, 24, 32, 64],
                              "exact finite sum of a polynomial over a fixed large range"),
    "sum_rational_interval": (sum_rational_interval, [32, 128, 512, 1024, 2048, 4096],
                              "exact finite sum of 1/(k^2+1)"),
    "series_laurent_quotient": (series_laurent_quotient, [32, 64, 128, 256, 384],
                                "Laurent series of exp(x)/sin(x) at zero"),
}
