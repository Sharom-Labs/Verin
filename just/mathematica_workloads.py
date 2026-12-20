"""Wolfram translations of Verin's benchmark workloads (`benchmarks/
workloads/`), keyed by the workload's program function, for the workload
table of `just bench-mathematica workloads`.

A translation is the same question asked with the closest built-in:
setup code (not measured), the measured body, and how the answer is
checked (`verin`: equal to Verin's result, entry by entry, after
`Together`; `antiderivative`: differentiates back to each integrand;
`groebner`: the same reduced basis; `null_space`: the same space).
Inputs come from the Rust programs themselves (their constant tables are
read from `crates/benchmarks/src/programs/`), so they cannot drift.
Functions without a translation are listed in `UNTRANSLATED` with why.
"""

from ast import literal_eval
import re
from functools import partial
from pathlib import Path

import mathematica_structural_workloads as structural

PROGRAMS = Path(__file__).resolve().parent.parent / "crates" / "benchmarks" / "src" / "programs"


def rust_table(file: str, name: str) -> list:
    """A `const NAME: [...] = [...];` table of strings or integers."""
    source = (PROGRAMS / file).read_text(encoding="utf-8")
    match = re.search(rf"const {name}: [^=]+= (\[.*?\]);\n", source, re.S)
    text, quoted = [], False
    for ch in match.group(1):
        if ch == '"':
            quoted = not quoted
        text.append({"(": "[", ")": "]"}.get(ch, ch) if not quoted else ch)
    body = re.sub(r",\s*([\]])", r"\1", "".join(text))
    return literal_eval(body)


def wl(text: str) -> str:
    return text.replace("**", "^")


def matrix(rows) -> str:
    return "{" + ", ".join("{" + ", ".join(wl(str(e)) for e in row) + "}" for row in rows) + "}"


def six(letter: str) -> list:
    if letter == "a":
        return [["1 + x" if (i + j) % 2 == 0 else "1 - x" for j in range(6)] for i in range(6)]
    if letter == "b":
        return [[f"x + {8 * i + j}" for j in range(6)] for i in range(6)]
    return rust_table("linear_algebra.rs", letter.upper())


def four(letter: str) -> list:
    return rust_table("linear_algebra.rs", letter.upper() + "D")


def suite_matrix(n: int, symbols: int) -> list:
    big = rust_table("matrix_solve.rs", "BIG")
    chosen = [(i, j) for i, j in rust_table("matrix_solve.rs", "LOCATIONS") if i <= n and j <= n][:symbols]
    return [["x" if (i, j) in chosen else str(big[i][j]) for j in range(n)] for i in range(n)]


def item(setup: str, body: str, check: str = "verin", notes: str = "") -> dict:
    return {"setup": setup, "body": body, "check": check, "notes": notes}


def linear_algebra(operation: str, letter: str) -> dict:
    if operation in ("inverse", "solve"):
        m = f"m = {matrix(four(letter))};"
        if operation == "inverse":
            return item(m, "Inverse[m]", "matrix_inverse",
                        "generic inverse; Verin adds det != 0 as a condition")
        return item(m + " b = {1, 1, 1, 1};", "LinearSolve[m, b]", "matrix_linear_solve",
                    notes="generic solution; Verin adds det != 0 as a condition")
    m = f"m = {matrix(six(letter))};"
    if operation == "is_nilpotent" and letter == "d":
        return item(m, "Most[CoefficientList[CharacteristicPolynomial[m, lambda], lambda]]",
                    "nilpotent_conditions", "all non-leading characteristic coefficients must vanish")
    bodies = {
        "determinant": ("Det[m]", ""),
        "characteristic_polynomial": ("CharacteristicPolynomial[m, lambda]",
                                      "Mathematica's sign convention det(m - lambda I) agrees for even n"),
        "row_reduce": ("RowReduce[m]", "generic case: symbolic pivots assumed nonzero on both sides"),
        "rank": ("MatrixRank[m]", "generic rank"),
        "null_space": ("NullSpace[m]", "bases may differ by scaling; compared as spaces"),
        "cofactor": ("(-1)^(1 + 1) Det[Drop[m, {1}, {1}]]", "no built-in cofactor: the minor's Det"),
        "cofactor_matrix": ("Table[(-1)^(i + j) Det[Drop[m, {i}, {j}]], {i, 6}, {j, 6}]",
                            "no built-in cofactor matrix: 36 minors by Det"),
        "is_nilpotent": ("AllTrue[Flatten[Expand[MatrixPower[m, 6]]], PossibleZeroQ]",
                         "no built-in: m^n == 0 tested"),
    }
    body, notes = bodies[operation]
    if operation in ("determinant", "characteristic_polynomial", "cofactor"):
        check = "matrix_polynomial"
    else:
        check = {"null_space": "null_space"}.get(operation, "verin")
    return item(m, body, check, notes)


def matrix_power(name: str) -> dict:
    if name.startswith("case_"):
        k = int(name[-1])
        if k == 3:
            rows = rust_table("matrix_power.rs", "CASE_3")
        else:
            rows = [[f"n + {8 * i + j if k == 2 else 1}" for j in range(8)] for i in range(8)]
        return item(f"m = {matrix(rows)};", "Expand[MatrixPower[m, 4]]",
                    notes="Expand: Verin's entries are expanded polynomials")
    exponent = 4 if name.startswith("fourth") else 16
    return item(f"m = {matrix(six(name[-1]))};", f"Expand[MatrixPower[m, {exponent}]]",
                notes="Expand: Verin's entries are expanded polynomials")


def matrix_solve(name: str) -> dict:
    match = re.fullmatch(r"(rank|row_reduce|determinant|multiply|add)_(\d+)_(\d+)", name)
    if match:
        operation, n, k = match.group(1), int(match.group(2)), int(match.group(3))
        body = {"rank": "MatrixRank[m]", "row_reduce": "RowReduce[m]", "determinant": "Det[m]",
                "multiply": "Expand[m . m]", "add": "m + m"}[operation]
        return item(f"m = {matrix(suite_matrix(n, k))};", body,
                    "rank" if operation == "rank" else "verin",
                    "pivots not compared" if operation == "row_reduce" else "")
    if name not in ("solve", "solve_symmetric"):
        return None
    symmetric = name == "solve_symmetric"
    rows = [[f"a{min(i, j)}{max(i, j)}" if symmetric else f"a{i}{j}" for j in range(3)] for i in range(3)]
    return item(f"m = {matrix(rows)}; b = {{b00, b10, b20}};", "LinearSolve[m, b]", "matrix_linear_solve",
                notes="generic solution; Verin adds det != 0 as a condition")


def pydy(name: str) -> dict | None:
    """The pendulum mass matrix and force vector from programs/pydy.rs."""
    n = dict(solve_one_link=1, solve_two_links=2, solve_three_links=3).get(name)
    if n is None:
        return None
    def tail(i):
        return "(" + "+".join(f"m{k}" for k in range(i, n + 1)) + ")"
    def sin(i):
        return f"Sin[q{i}[t]]"
    def cos(i):
        return f"Cos[q{i}[t]]"
    rows = [[tail(0)] + [f"-l{j-1}*{sin(j)}*{tail(j)}" for j in range(1, n + 1)]]
    rhs = ["F[t]" + "".join(f"+l{i-1}*u{i}[t]^2*{cos(i)}*{tail(i)}" for i in range(1, n + 1))]
    for i in range(1, n + 1):
        rows.append([rows[0][i]] + [
            f"l{i-1}^2*{tail(i)}" if i == j else
            f"l{i-1}*l{j-1}*({sin(i)}*{sin(j)}+{cos(i)}*{cos(j)})*{tail(max(i,j))}"
            for j in range(1, n + 1)
        ])
        rhs.append(f"-g*l{i-1}*{cos(i)}*{tail(i)}" + "".join(
            f"+l{i-1}*l{j-1}*({sin(j)}*{cos(i)}-{sin(i)}*{cos(j)})*u{j}[t]^2*{tail(max(i,j))}"
            for j in range(1, n + 1) if j != i
        ))
    # Rational points on the unit circle preserve the sine/cosine relation.
    points = []
    for shift in (1, 4, 8):
        rules = [f"m{i}->{shift+i+3}" for i in range(n + 1)] + ["F[t]->5", "g->11"]
        for i in range(1, n + 1):
            k = shift + i
            rules += [f"l{i-1}->{i+2}", f"u{i}[t]->{k+1}",
                      f"{sin(i)}->{2*k}/{1+k*k}", f"{cos(i)}->{1-k*k}/{1+k*k}",
                      f"Tan[q{i}[t]]->{2*k}/({1-k*k})", f"Cot[q{i}[t]]->({1-k*k})/{2*k}",
                      f"Sec[q{i}[t]]->{1+k*k}/({1-k*k})", f"Csc[q{i}[t]]->{1+k*k}/{2*k}",
                      f"q{i}[t]->2*ArcTan[{k}]"]
        points.append("{" + ",".join(rules) + "}")
    return item(f"m = {matrix(rows)}; b = {{{','.join(rhs)}}}; ps = {{{','.join(points)}}};",
                "LinearSolve[m, b]", "sampled_linear_solve",
                "generic solution; checked at three exact nonsingular real specializations")


def groebner(name: str) -> dict:
    tables = {"katsura_3": ("KATSURA_3", "x0, x1, x2"), "katsura_4": ("KATSURA_4", "x0, x1, x2, x3"),
              "czichowski": ("CZICHOWSKI", "x, t"), "cyclic_4": ("CYCLIC_4", "a, b, c, d")}
    order = "Lexicographic" if name.endswith("lexicographic") else "DegreeLexicographic"
    if name.startswith("coloring"):
        edges = rust_table("groebner.rs", "EDGES")[: int(name.split("_")[1])]
        polys = [f"x{v}^3 - 1" for v in range(1, 13)] + [f"x{a}^2 + x{a}*x{b} + x{b}^2" for a, b in edges]
        variables, order = ", ".join(f"x{v}" for v in range(1, 13)), "Lexicographic"
    elif name == "minimal_polynomial":
        polys = ["x^3 + x + 1", "y^2 + y + 1", "(x + y)*z - (x^2 + y)"]
        variables, order = "x, y, z", "Lexicographic"
    else:
        key = name.rsplit("_", 1)[0]
        table, variables = tables[key]
        polys = [wl(p) for p in rust_table("groebner.rs", table)]
    return item(f"ps = {{{', '.join(polys)}}}; vs = {{{variables}}}; ord = {order};",
                f"GroebnerBasis[ps, vs, MonomialOrder -> {order}]", "groebner",
                notes=f"order {order}")


def algebra(name: str) -> dict | None:
    if name == "expand_nothing_to_do":
        return item("p = 3*x^2*y*z^7 + 7*x*y*z^2 + 4*x + x*y^4;", "Expand[p]")
    if name == "expand_products":
        return item("", "{Expand[(x + y)*z], Expand[(x + z)*(x + y)*(y + z)]}")
    factors = {
        "factor_square_free_layers": "(x^30 - 1)*(x + 2)^3",
        "factor_rational_function": "(x^10 - 1)/(x^30 + 1)",
        "factor_multivariate_lifting": "(x^3 + x*y + y^2 + 1)*(x^2 + x*y^2 + y^3 + 2)",
    }
    if name in factors:
        return item(f"f = {factors[name]};", "Factor[f]", "factorization")
    if not name.startswith("gcd_"):
        return None
    family, n = name.removeprefix("gcd_").rsplit("_", 1)
    n = int(n)
    y = [f"y{i}" for i in range(1, n + 1)]
    ysum, x = " + ".join(y), "x"
    if family == "linear_dense":
        d = f"(1 + x + {ysum})^2"
        f, g = f"{d}*(-2 + x - ({ysum}))^2", f"{d}*(2 + x + {ysum})^2"
    elif family == "sparse_high_degree":
        powers = " + ".join([f"x^{n + 1}"] + [f"{v}^{n + 1}" for v in y])
        f, g = f"(1 + {powers})*(-2 + {powers})", f"(1 + {powers})*(2 + {powers})"
    elif family == "quadratic_non_monic":
        rest_sq = " + ".join(f"{v}^2" for v in y[1:]) or "0"
        rest = " + ".join(y[1:]) or "0"
        d = f"(1 + x^2*y1^2 + {rest_sq})"
        f, g = f"{d}*(-1 + x^2 - y1^2 + {rest_sq})", f"{d}*(2 + x*y1 + {rest})^2"
    elif family == "sparse_non_monic":
        mono = "*".join(["x"] + y)
        f, g = f"(-1 + {mono})*(3 + {mono})", f"(-1 + {mono})*(-3 + {mono})"
    elif family == "gaussian_integer":
        d = f"((-x + I*y1)*{n})"
        f = f"(-I*x^{n} - 2*y1*y3 - I*(-y2 + {n}) - I*(y4 + y5))*{d}"
        g = f"(-I*x^{n + 1} - 2*y1*(y3 + {n}) - I*(-y2 + {n + 1}) - I*(y4 + y5))*{d}"
        return item(f"f = {f}; g = {g};", "PolynomialGCD[f, g, Extension -> I]", "unit",
                    "over the Gaussian integers; equal up to a unit")
    else:
        return None
    return item(f"f = {f}; g = {g};", "PolynomialGCD[f, g]", "unit", "equal up to sign")


def _integrands(name: str) -> list[str]:
    def total(n, term):
        return " + ".join(term(i) for i in range(n))

    def chain(n):
        return total(n, lambda i: f"x*Exp[{i + 1}*x]")

    match = re.fullmatch(r"(\w+)::<(.*)>", name)
    kind, args = match.group(1), [a.strip() for a in match.group(2).split(",")]
    if kind == "risch":
        family, n = int(args[0]), int(args[1])
        if family == 1:
            return [f"x^{n}*Exp[x]"]
        if family == 2:
            return [f"({total(n - 1, lambda i: f'{i + 1}*Exp[{i + 1}*x]')})/(1 + {total(n - 1, lambda i: f'Exp[{i + 1}*x]')})"]
        return [f"1 + {total(n - 1, lambda i: f'Log[x]^{i + 1}')}"]
    if kind == "parts":
        return [chain(int(args[0]))]
    if kind == "cyclic":
        return [f"x^{args[0]}*Cos[x]*Exp[x/4]"]
    if kind == "powers":
        return [["Sin[x]^7*Cos[x]^4", "Tan[x]^7*Sec[x]^4", "Cot[x]^9*Csc[x]^3", "Sin[x]^5*Cos[x]^6"][int(args[0])]]
    return [[
        "(Cot[x]^2 + 1)^3*Csc[x]^2*Cot[x]^3",
        "(Sec[x]^2 + Tan[x]*Sec[x])^2/(Sec[x] + Tan[x])^2",
        "x^3*Exp[-x^4]*(1 + x^4)^2",
        "Exp[Cos[x^2]]*Sin[x^2]*x*(1 + Cos[x^2])",
    ][int(args[0])]]


def transcendental(name: str) -> dict:
    if name == "nested":
        integrands = ["Exp[x]*Cos[Exp[x]]", "Exp[2*x]*Cos[Exp[x]]", "Exp[10*x]*Sin[Exp[x]]",
                      " + ".join(f"x*Exp[{i + 1}*x]" for i in range(7))]
    elif name == "issue_10847":
        integrands = ["(4*x^4+4*x^3+16*x^2+12*x+8)/(x^6+2*x^5+3*x^4+4*x^3+3*x^2+2*x+1)"]
    elif name == "issue_26930":
        integrands = ["x^(4/3)*Log[x]"]
    else:
        integrands = _integrands(name)
    notes = "explicit Risch method has no Mathematica counterpart: plain Integrate" if "true" in name else ""
    return item(f"fs = {{{', '.join(integrands)}}}; ps = {{7/3, 29/7}}; as = x > 0;",
                "Integrate[#, x] & /@ fs", "checked_primitives", notes)


def integration(name: str) -> dict | None:
    if name == "exponential_convolution":
        return item("f = k*u0*Exp[l*u]*Exp[-k*u]; as = t > 0 && k > 0 && l > 0 && u0 > 0; "
                    "ps = {{t -> 1, k -> 1, l -> 1, u0 -> 3}, {t -> 1, k -> 1, l -> 2, u0 -> 3}, "
                    "{t -> 1, k -> 2, l -> 1, u0 -> 3}}; e = {3, 3*Exp[1]-3, 6-6*Exp[-1]};",
                    "Piecewise[{{Integrate[f /. l -> k, {u, 0, t}, Assumptions -> (as /. l -> k)], k == l}}, "
                    "Integrate[f, {u, 0, t}, Assumptions -> as && k != l]]",
                    "definite_rate_cases", "same exact specializations, including resonance")
    if name == "finite_affine_parts":
        return item("f = (2+x)^2*Exp[a*x]; ps = {{a -> 0}, {a -> 1}}; e = {19/3, 5*Exp[1]-2};",
                    "Piecewise[{{Integrate[f /. a -> 0, {x, 0, 1}], a == 0}}, "
                    "Integrate[f, {x, 0, 1}, Assumptions -> Element[a, Reals] && a != 0]]",
                    "definite_rate_cases", "both rate branches; checked at zero and nonzero rate")
    if name.startswith("polynomial_degree_"):
        n = int(name.rsplit("_", 1)[1])
        return item(f"f = Sum[(k + 1)*x^k, {{k, 0, {n - 1}}}] + (x + 3)^5*(2*x - 1)^4;",
                    "{Integrate[f, x]}", "antiderivative_single")
    if name == "risch_logarithm_of_one":
        return item("f = Log[Exp[0*x]];", "{Integrate[f, x]}", "antiderivative_single")
    if name == "risch_powers_of_logarithm_one":
        return item("f = 1;", "{Integrate[f, x]}", "antiderivative_single")
    if name == "hermite_repeated_denominator":
        return item("f = 1/(x^2 + 1)^2;", "{Integrate[f, x]}", "antiderivative_single",
                    "explicit Hermite method compared with plain Integrate")
    if name == "rational_quadratic":
        return item("f = 1/(a + b*x^2); fs = {1/a, 1/(b*x^2), f};",
                    "Integrate[#, x] & /@ fs", "quadratic_antiderivative",
                    "compares exact derivatives on each of the three coefficient branches")
    primitives = {
        "nested_radical::<false>": ("Sqrt[x + Sqrt[x]]", "x > 0", "{7/3, 29/7}"),
        "nested_radical::<true>": ("(2*x+3+Sqrt[4*x+5])^(3/2)", "x > 0", "{7/3, 29/7}"),
        "linear_radical::<false>": ("(5*x^3+4)/Sqrt[2+3*x]", "x > 0", "{7/3, 29/7}"),
        "linear_radical::<true>": ("Sqrt[(a-x)/(a+x)]/x", "a > x > 0", "{1/11, 2/11}"),
        "symbolic_quadratic_radical::<0>": ("1/Sqrt[a+b*x+c*x^2]", "a>0 && b>0 && c>0 && x>0", "{7/3, 29/7}"),
        "symbolic_quadratic_radical::<1>": ("(d+e*x)/Sqrt[a+b*x+c*x^2]", "a>0 && b>0 && c>0 && x>0 && Element[{d,e}, Reals]", "{7/3, 29/7}"),
        "symbolic_quadratic_radical::<2>": ("1/(a*x^2+b*x+c)^(5/2)", "a>0 && b>0 && c>0 && x>0", "{7/3, 29/7}"),
        "bondarenko_radical::<0>": ("1/(Sqrt[1+x]*(x+Sqrt[1+Sqrt[1+x]]))", "x > 0", "{7/3, 29/7}"),
        "bondarenko_radical::<1>": ("x/(x+Sqrt[1-Sqrt[1+x]])", "-1 < x < 0", "{-1/3, -2/7}"),
    }
    primitives.update({
        "elementary_coordinate::<0>": ("x^2*(2+3*x^4)^(1/4)", "x > 0", "{7/3, 29/7}"),
        "elementary_coordinate::<1>": ("Sqrt[3*x^2+7]/(x+1)^2", "x > 0", "{7/3, 29/7}"),
        "elementary_coordinate::<2>": ("1/((1-Sin[x])*(2+Cos[x]))", "0 < x < Pi/2", "{1/7, 2/7}"),
        "elementary_coordinate::<3>": ("1/(Exp[x/2]+Exp[x/3])", "x > 0", "{7/3, 29/7}"),
        "elementary_coordinate::<4>": ("ArcTanh[Tanh[2+x]]^4", "Element[x, Reals]", "{7/3, 29/7}"),
        "elementary_coordinate::<5>": ("x*ArcTanh[Tanh[a+b*x]]^3", "Element[{x,a,b}, Reals]", "{7/3, 29/7}"),
    })
    if name in primitives:
        f, assumptions, points = primitives[name]
        # Mathematica returns its generic primitive under the stated real cell.
        return item(f"fs = {{{f}}}; ps = {points}; as = {assumptions};",
                    "{Integrate[First[fs], x, Assumptions -> as]}", "checked_primitives",
                    "compares a generic real branch; Verin checks completeness and derivative independently")
    return None


SERIES_ITEMS = {
    "sine_times_cosine": 3, "sine_minus_identity_times_cosine": 4, "sine_plus_cubed_sine": 5,
    "sine_with_parameter": 6, "fifth_power_of_sine_times_exponential": 7, "sine_of_three_symbols": 8,
    "tangent_of_sine": 9, "tangent_of_puiseux_sum": 10, "cosine_of_puiseux_sum": 13,
}


def series(name: str) -> dict | None:
    def scale_puiseux(source):
        # Mathematica needs an integer order. Use a = t^15 on the
        # positive real germ, where the powers become integer powers.
        scaled = _wolfram_calls(source).replace("a^(2/5)", "t^6").replace("a^(2/3)", "t^10")
        return re.sub(r"\ba\b", "t^15", scaled)

    items = rust_table("series.rs", "EXPANSIONS")
    if name == "ring_series_test":
        calls = ", ".join(f"(Normal[Series[{scale_puiseux(e)}, {{t, 0, {n.split('/')[0]}}}]] /. t -> a^(1/15))"
                          if isinstance(n, str) and n.endswith("/15") else
                          f"Normal[Series[{_wolfram_calls(e)}, {{a, 0, {n}}}]]" for e, n in items)
        return item("", "{" + calls + "}", "structural_values", "Puiseux items: Series to the same inclusive order")
    if name in SERIES_ITEMS:
        e, n = items[SERIES_ITEMS[name]]
        if isinstance(n, str) and n.endswith("/15"):
            p = n.split("/")[0]
            return item(f"f = {scale_puiseux(e)}; p = {p};", "Series[f, {t, 0, p}]", "puiseux_series_value",
                        "compare the same germ and order in the integer coordinate t = a^(1/15)")
        if name == "tangent_of_sine":
            return item(f"f = {_wolfram_calls(e)}; p = {n}; as = Cos[b+c+Sin[4]] != 0;",
                        "Series[f, {a, 0, p}]", "guarded_series_value",
                        "compare the polynomial and order away from the tangent poles at the center")
        return item(f"f = {_wolfram_calls(e)}; p = {n};", "Series[f, {a, 0, p}]", "series_value",
                    "compare the polynomial and the local series precision")
    return None


def limits(name: str) -> dict | None:
    if name == "gruntz_evaluation":
        fs = ", ".join(_wolfram_calls(e) for e in rust_table("limits.rs", "ITEMS"))
        return item(f"fs = {{{fs}}};", "Limit[#, x -> Infinity] & /@ fs", "limit_values")
    return None


def numeric(name: str) -> dict | None:
    source = (PROGRAMS / "numeric.rs").read_text(encoding="utf-8")
    match = re.search(rf'^    {re.escape(name)}: "([^"\n]+)", ([0-9_]+);$', source, re.M)
    if not match:
        return None
    expression, digits = match.groups()
    coordinate = re.fullmatch(r"arctan\(x=([^,]+), y=([^,]+)\)", expression)
    if coordinate:
        body = f"ArcTan[{coordinate[1]}, {coordinate[2]}]"
    else:
        body = _wolfram_calls(expression)
    return item(f"f = {body}; p = {int(digits.replace('_', ''))};", "N[f, p]", "enclosure",
                "same decimal precision; Verin also guarantees an enclosure")


def simplification(name: str) -> dict | None:
    if name == "issue_17141_slow":
        return item("f = 2^((Pi + 2*I*Log[-1 + Sqrt[1 - 2*I] + I])^2/4);", "Simplify[f]", "constant_identity",
                    "same principal-branch logarithmic form in setup")
    return None


def _wolfram_calls(text: str) -> str:
    out = text
    for name, head in (("sin", "Sin"), ("cos", "Cos"), ("tan", "Tan"), ("exp", "Exp"), ("log", "Log"),
                       ("arctan", "ArcTan"), ("arcsin", "ArcSin"), ("sqrt", "Sqrt"), ("gamma", "Gamma")):
        out = re.sub(rf"\b{name}\(", head + "⟦", out)
    # Close each ⟦ with ] by matching parentheses.
    result, stack = [], []
    for ch in out:
        if ch == "⟦":
            result.append("[")
            stack.append("]")
        elif ch == "(":
            result.append("(")
            stack.append(")")
        elif ch == ")":
            result.append(stack.pop())
        else:
            result.append(ch)
    return "".join(result).replace("**", "^")


def solving(name: str) -> dict | None:
    if name == "cubic_fit":
        return item("vs = {c0,c1,c2,c3}; ps = {x0,x1,y00,y10,y01,y11}; as = Reals; "
                    "f = c0 + c1*x + c2*x^2 + c3*x^3; eqs = {f /. x -> x0, f /. x -> x1, "
                    "D[f,x] /. x -> x0, D[f,x] /. x -> x1}; eqs = Thread[eqs == {y00,y10,y01,y11}];",
                    "Reduce[And @@ eqs, vs, Reals]", "cubic_fit_solutions",
                    "compares complete coefficient and data conditions at real abscissas from all order cells")
    match = re.fullmatch(r"rational_symbol_(?:gauss_)?(\d+)", name)
    if match:
        n = int(match.group(1))
        m = rust_table("solving.rs", "M")
        eqs = ", ".join("y*(" + " + ".join(f"{m[i][j]}*x{j}" for j in range(n))
                        + f" + {m[i][n]}) == 0" for i in range(n))
        vs = ", ".join(f"x{j}" for j in range(n))
        return item(f"eqs = {{{eqs}}}; vs = {{{vs}}}; ps = {{y}}; as = Complexes;",
                    "Reduce[And @@ eqs, vs, Complexes]", "conditional_solutions",
                    "Reduce, not generic Solve: includes the y = 0 case")
    match = re.fullmatch(r"sparse_(?:gauss_)?(\d+)", name)
    if match:
        n = int(match.group(1))
        eqs = ", ".join(f"x{i} + y{i} == 0, x{i} - y{i} + 1 == 0" for i in range(n))
        vs = ", ".join([f"x{i}" for i in range(n)] + [f"y{i}" for i in range(n)])
        return item(f"eqs = {{{eqs}}}; vs = {{{vs}}};", "Solve[eqs, vs]", "solutions")
    match = re.fullmatch(r"sparse_polynomial_(\d+)", name)
    if match:
        n = int(match.group(1))
        eqs = ", ".join(f"x{i}^2 + y{i}^2 == 1, x{i} + y{i} == 2" for i in range(n))
        vs = ", ".join([f"x{i}" for i in range(n)] + [f"y{i}" for i in range(n)])
        return item(f"eqs = {{{eqs}}}; vs = {{{vs}}};", "Solve[eqs, vs]", "exact_finite_solutions")
    match = re.fullmatch(r"rational_(?:gauss_)?(\d+)", name)
    if match:
        n = int(match.group(1))
        m = rust_table("solving.rs", "M")
        eqs = ", ".join(" + ".join(f"{m[i][j]}*x{j}" for j in range(n)) + f" + {m[i][n]} == 0" for i in range(n))
        vs = ", ".join(f"x{j}" for j in range(n))
        return item(f"eqs = {{{eqs}}}; vs = {{{vs}}};", "Solve[eqs, vs]", "solutions")
    return None


def minimal(name: str) -> dict:
    expression = (PROGRAMS / "minimal.rs").read_text(encoding="utf-8")
    body = re.search(r'let expr = parse\(\s*"(.*?)",\s*\)\?;', expression, re.S).group(1)
    body = " ".join(body.split()).replace("**", "^")
    return item("p = 4000000*x^3 - 239960000*x^2 + 4782399900*x - 31663998001; "
                f"With[{{polynomial = p /. x -> Slot[1]}}, "
                f"e = ({body}) /. {{r1 -> Root[Function[polynomial], 1], r2 -> Root[Function[polynomial], 2]}}];",
                "MinimalPolynomial[e, x]", "verin",
                "roots 1 and 2 of the cubic in Mathematica's order (smallest real first)")


def matrix_spaces(name: str) -> dict:
    operation, letter = name.rsplit("_", 1)
    if operation not in ("echelon_form", "row_space", "column_space"):
        return linear_algebra(operation, letter)
    setup = f"m = {matrix(six(letter))}; "
    echelon = ("Module[{a0 = m, pivot = 1, pos}, Do["
               "pos = SelectFirst[Range[pivot, Length[a0]], !PossibleZeroQ[a0[[#, col]]] &, Missing[]]; "
               "If[MissingQ[pos], Continue[]]; a0[[{pivot, pos}]] = a0[[{pos, pivot}]]; "
               "Do[a0[[j]] = Together[a0[[j]] - a0[[j,col]]/a0[[pivot,col]]*a0[[pivot]]], "
               "{j, pivot+1, Length[a0]}]; If[++pivot > Length[a0], Break[]], "
               "{col, Length[First[a0]]}]; a0]")
    if operation == "echelon_form":
        return item(setup, echelon, "echelon_space", "Wolfram Language elimination to unreduced echelon form")
    if operation == "row_space":
        return item(setup, "Select[RowReduce[m], !AllTrue[#, PossibleZeroQ] &]", "row_space",
                    "basis vectors may differ; compare the row span")
    return item(setup, "Select[RowReduce[Transpose[m]], !AllTrue[#, PossibleZeroQ] &]", "column_space",
                "basis vectors may differ; compare the column span")


def matrix_entries(name: str) -> dict | None:
    if name == "entries":
        return item("m = ConstantArray[0, {5,5}];", "Flatten[Table[m[[i,j]], {i,5}, {j,5}]]",
                    "zero_entries", "25 individual entry reads")
    return None


def many_generators(name: str) -> dict | None:
    match = re.fullmatch(r"(degree|is_linear)_(\d+)", name)
    if not match:
        return None
    n = int(match[2])
    query = "Max[Total /@ First /@ CoefficientRules[f,vs]]"
    return item(f'vs = Array[Symbol["x" <> ToString[#-1]] &, {n}]; f = vs[[{n//2+1}]];',
                query + (" <= 1" if match[1] == "is_linear" else ""), "verin",
                "total degree in all explicitly named generators")


def modular_gcd(name: str) -> dict | None:
    if name == "mathematica_trial":
        common, cofactor = "(1+x+y+z)^4+1", "(1+x+y+z)^4+2"
    else:
        degree = {"height_small": 2, "height_medium": 4, "height_large": 7}.get(name)
        if degree is None:
            return None
        common, cofactor = f"(1+x+y+z)^{degree}+2^6400", "x+y+1"
    return item(f"e = Expand[{common}]; f = Expand[e*({cofactor})]; g = Expand[e*({cofactor}+1)];",
                "PolynomialGCD[f,g]", "known_gcd", "same expanded inputs, exact gcd up to a unit")


def remainder_sequences(name: str) -> dict | None:
    match = re.fullmatch(r"(pseudo_remainder|subresultants)_(.+)_(\d+)", name)
    if not match:
        return None
    operation, family, count = match.groups()
    y = [f"y{i}" for i in range(1, int(count) + 1)]
    if family == "linear_dense":
        total = "+".join(y)
        common, left, right = f"(1+x+{total})^2", f"(-2+x-({total}))^2", f"(2+x+{total})^2"
    elif family == "quadratic_non_monic":
        total = "+".join(y[1:]) or "0"
        sq = "+".join(f"{v}^2" for v in y[1:]) or "0"
        common, left, right = f"1+x^2*y1^2+{sq}", f"-1+x^2-y1^2+{sq}", f"(2+x*y1+{total})^2"
    elif family == "sparse_high_degree":
        total = "+".join(f"{v}^{len(y)+1}" for v in ["x", *y])
        common, left, right = f"1+{total}", f"-2+{total}", f"2+{total}"
    elif family == "sparse_non_monic":
        total = "*".join(["x", *y])
        common, left, right = f"-1+{total}", f"3+{total}", f"-3+{total}"
    else:
        return None
    # PolynomialRemainder uses the coefficient field. Scale first to ask
    # for the same pseudo-remainder over the coefficient polynomial ring.
    setup = (f"f = ({common})*({left}); g = ({common})*({right}); "
             "deg[z_] := Exponent[z,x]; lc[z_] := Coefficient[z,x,deg[z]]; "
             "prem[u_,v_] := With[{a0 = Expand[u], b0 = Expand[v]}, "
             "If[deg[a0]<deg[b0], a0, Expand[Cancel[PolynomialRemainder[lc[b0]^(deg[a0]-deg[b0]+1)*a0,b0,x]]]]];")
    if operation == "pseudo_remainder":
        return item(setup, "prem[f,g]", "polynomial_values", "scaled Wolfram Language PolynomialRemainder")
    # Standard subresultant PRS; Mathematica's Subresultants returns the
    # scalar principal coefficients, not the polynomials in this workload.
    body = ("Module[{a0 = Expand[f], b0 = Expand[g], seq, d, m0, h, b, l, c}, "
            "If[deg[a0]<deg[b0], {a0,b0}={b0,a0}]; seq={a0,b0}; m0=deg[b0]; d=deg[a0]-m0; "
            "h=(-1)^(d+1)*prem[a0,b0]; l=lc[b0]; c=-l^d; "
            "While[h=!=0, AppendTo[seq,h]; {a0,b0,d,m0}={b0,h,m0-deg[h],deg[h]}; b=-l*c^d; "
            "h=Expand[Cancel[prem[a0,b0]/b]]; l=lc[b0]; c=If[d>1,Cancel[(-l)^d/c^(d-1)],-l]]; seq]")
    return item(setup, body, "polynomial_values", "Wolfram Language subresultant PRS, not scalar Subresultants")


def printing(name: str) -> dict | None:
    match = re.fullmatch(r"(nested_logarithm|nested_arctan2|binomial|matrix)_(text|latex)_(\d+)", name)
    if not match:
        return None
    kind, form, n = match.groups()
    source = {
        "nested_logarithm": f"Nest[Log,x,{n}]",
        "nested_arctan2": f"Nest[ArcTan[#,#] &,x,{n}]",
        "binomial": f"Expand[(x+y)^{n}]",
        "matrix": f"Table[x^(i+j), {{i,0,{int(n)-1}}}, {{j,0,{int(n)-1}}}]",
    }[kind]
    if form == "text":
        return item(f"f = {source};", "ToString[f, InputForm, PageWidth -> Infinity]", "printed_input",
                    "compare decoded expressions, not printer spelling or byte length")
    return item(f"f = {source};", "ToString[f, TeXForm, PageWidth -> Infinity]", "printed_tex",
                "compare decoded mathematical meaning, not layout or byte length")


CORE_ARITHMETIC = {
    "negate": "-x", "add_symbol_one": "x+1", "add_one_symbol": "1+x", "add_two_symbols": "x+y",
    "add_three_symbols": "x+y+z", "multiply_two_symbols": "x*y", "multiply_three_symbols": "x*y*z",
    "divide_symbols": "x/y", "divide_two_by_symbol": "2/y", "power_two": "x^2", "power_hundred": "x^100",
}


def core_arithmetic(name: str) -> dict | None:
    note = "single construction; no speed verdict without positive counts on both sides"
    if name in CORE_ARITHMETIC:
        return item("", CORE_ARITHMETIC[name], "verin", note)
    if name == "add_to_five_thousand_terms":
        return item('vs = Array[Symbol["a"<>ToString[#-1]]&,5000]; f = Total[vs];', "f+First[vs]", "verin")
    if name == "power_products_compare":
        return item("", "{UnsameQ[x^2*y^2,y^2*x^2], SameQ[2^x*2^(2*x),2^(3*x)]}",
                    "boolean_vector", "structural equality, not symbolic equality")
    return None


TRANSLATORS = {
    "linear_algebra": lambda name: linear_algebra(*name.rsplit("_", 1)),
    "matrix_spaces": matrix_spaces,
    "matrix_entries": matrix_entries,
    "many_generators": many_generators,
    "modular_gcd": modular_gcd,
    "remainder_sequences": remainder_sequences,
    "core_arithmetic": core_arithmetic,
    "matrix_power": matrix_power,
    "matrix_solve": matrix_solve,
    "pydy": pydy,
    "groebner": groebner,
    "algebra": algebra,
    "polys": lambda name: algebra(name) if name.startswith("gcd_") else None,
    "transcendental": transcendental,
    "integration": integration,
    "limits": limits,
    "simplification": simplification,
    "series": series,
    "solving": solving,
    "minimal": minimal,
    "numeric": numeric,
    "printing": printing,
    "calculus": partial(structural.calculus, item=item),
    "gait": partial(structural.gait, item=item),
    "repeated": partial(structural.repeated, item=item),
    "large_expressions": partial(structural.large_expressions, item=item),
}

UNTRANSLATED = {
    "large_expressions::jacobian_with_respect_to_symbols": "requires local benchmarks/eom.txt (VERIN_SYMPY_BENCHMARKS)",
    "gait::gait_jacobian": "requires local Gait2D fixtures (VERIN_SYMPY_BENCHMARKS)",
}


def translate(function: str) -> dict | None:
    module, _, name = function.partition("::")
    translator = TRANSLATORS.get(module)
    if translator is None:
        return None
    try:
        return translator(name)
    except (KeyError, ValueError, AttributeError, IndexError):
        return None


def why_untranslated(function: str) -> str:
    for prefix, reason in UNTRANSLATED.items():
        if function.startswith(prefix):
            return reason
    return "not translated in this pass"
