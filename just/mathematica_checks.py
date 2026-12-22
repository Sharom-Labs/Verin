"""Comparing Mathematica's answer with Verin's, in the kernel, after the
measured calls. Each check is Wolfram code that reads the measured result
`r` and sets `ok` (True, False) and `detail` (text).

- fingerprint: both results evaluated exactly at the same rational point
  must be identical (Verin evaluates its own result in its process).
- fingerprint_unit: the same up to a sign (gcds).
- planted_polynomial_gcd: both complete outputs equal the planted divisor
  up to a nonzero rational unit.
- exact_rational_value: both outputs are the same exact rational scalar.
- exact_polynomial_value: both outputs are the same full polynomial in y.
- exact_polynomial_linear_solve: both outputs solve the full system over Q(x).
- quadratic_extension_factors: coverage control; check the reference split
  without ranking rational factoring against a different coefficient field.
- factors: the same multiset of (total degree, multiplicity) of the
  non-constant factors, and the products agree at the point.
- groebner: the same reduced basis once each element is made monic.
- antiderivative: each side's result differentiates back to the integrand
  (numerically, 40 digits, at two points); antiderivatives may differ by a
  constant.
- antiderivative_log_power: exact derivative residual on x > 0; high-degree
  logarithm polynomials suffer catastrophic cancellation at fixed precision.
- series: the same polynomial part.
- series_exact_cutoff: the same full truncation and first omitted order.
- solutions: identical finite sets of exact solution tuples, after
  decoding Verin's indexed algebraic roots in Verin order.
- equal: the same value (limits).
- simplify: the same value and sampled domain, with no larger Verin answer.
"""

import ast
import json
import re

from mathematica_matrix_sweeps import EXACT_MATRIX_CHECKS, exact_check, independent_check
from mathematica_verin import to_wolfram


_SUPERSCRIPTS = "⁰¹²³⁴⁵⁶⁷⁸⁹"
_INDEXED_ROOT = re.compile(
    rf'Expression\.parse\("root\(\(t ↦ ([0-9t·+ −{_SUPERSCRIPTS}-]+)\), (\d+)\)"\)'
)

# Mathematica uses a different Root index order. Order exact algebraic
# keys, not approximations: nearly equal real parts need not be ties.
_VERIN_ROOT_ORDER = """
Clear[verinIndexedRoot, verinRootList, verinRootKey, verinKeyLess];
verinKeyLess[a_, b_] := Module[{i = 1},
  While[i <= Length[a] && a[[i]] === b[[i]], i++];
  If[i > Length[a], False,
    Which[TrueQ[a[[i]] < b[[i]]], True, TrueQ[b[[i]] < a[[i]]], False,
      True, Throw[$Failed, verinRootOrderFailure]]]
];
verinRootKey[z_] := Module[{x = RootReduce[Re[z]], y = RootReduce[Im[z]]},
  {If[y === 0, 0, 1], x, RootReduce[Abs[y]], y}
];
verinRootList[p_] := verinRootList[p] = Module[{d, roots, keys},
  d = Exponent[p, verinRootVariable];
  If[!IntegerQ[d] || d < 1, Throw[$Failed, verinRootOrderFailure]];
  roots = Table[Root[Evaluate[Function[Evaluate[p /. verinRootVariable -> Slot[1]]]], j], {j, d}];
  keys = {verinRootKey[#], #} & /@ roots;
  Sort[keys, verinKeyLess[#1[[1]], #2[[1]]] &][[All, 2]]
];
verinIndexedRoot[p_, i_Integer] := Module[{roots = verinRootList[p]},
  If[0 <= i < Length[roots], roots[[i + 1]], Throw[$Failed, verinRootOrderFailure]]
];
"""


def _solution_code(result: str) -> str:
    def replace(match):
        poly = re.sub(f"[{_SUPERSCRIPTS}]+",
                      lambda m: "**" + m[0].translate(str.maketrans(_SUPERSCRIPTS, "0123456789")),
                      match[1])
        poly = poly.replace("·", "*").replace("−", "-").replace("t", "verinRootVariable")
        return f"verinIndexedRoot({poly}, {match[2]})"

    source = _INDEXED_ROOT.sub(replace, _finite_set(result))
    if "Expression.parse" in source:
        raise ValueError("unsupported parsed expression in the finite solution set")
    return to_wolfram(source)


def _quote(text: str) -> str:
    return json.dumps(text)


def _finite_set(result: str) -> str:
    result = result.replace('Expression.parse("FiniteSet")(', "FiniteSet(")
    try:
        node = ast.parse(result, mode="eval").body
    except SyntaxError as error:
        raise ValueError("invalid solution code") from error
    if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
            and node.func.id == "solution" and len(node.args) == 3):
        node = node.args[2]
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "FiniteSet":
        return ast.get_source_segment(result, node)
    raise ValueError("not a complete finite solution set")


def _complete_solution_graph(item, listed):
    """An exact check without converting or ordering individual algebraic roots."""
    parameter, polynomial, lift = item["solution_graph"]
    return f"""
Clear[verinIndexedRoot, verinGraphRoot];
{{v, q, lift}} = {{{parameter}, {polynomial}, {lift}}};
w = First[DeleteCases[vs, v]];
inputs = Subtract @@@ eqs;
graph = {{q, w - lift}};
(* Check that the graph presents exactly the original ideal and that
   every index denotes a distinct point. *)
conform = GroebnerBasis[inputs, {{w, v}}] === GroebnerBasis[graph, {{w, v}}] &&
  Exponent[PolynomialGCD[q, D[q, v]], v] === 0;
verinIndexedRoot[p_, i_Integer] := If[
  Expand[(p /. verinRootVariable -> v) - q] === 0,
  verinGraphRoot[i], Throw[$Failed, verinGraphFailure]];
cs = Catch[ToExpression[{_quote(listed)}], verinGraphFailure];
indices = Range[0, Exponent[q, v] - 1];
expected = Table[{{x, y}} /. {{v -> verinGraphRoot[i], w -> (lift /. v -> verinGraphRoot[i])}},
                 {{i, indices}}];
expected = Map[Expand, expected, {{2}}];
ok = conform && ListQ[cs] && Sort[Map[Expand, cs, {{2}}]] === Sort[expected];
detail = If[ok, "exact complete indexed solution graph", "not the expected full indexed solution graph"];
"""


def stored_check(kind, item, verin):
    """Return setup and an exact witness for cases with a stored timing."""
    if kind == "matrix_algebraic_spectrum" and "root_fibre_witness" in item:
        # Every root index of each shifted quintic is present exactly once.
        # Index permutations are irrelevant for complete fibres, so do not
        # isolate individual roots merely to compare the two orders.
        roots = ", ".join(verin["result"].split("; "))
        values = _solution_code(f"FiniteSet(Tuple({roots}))")
        return item["root_fibre_witness"], (
            'Clear[verinIndexedRoot]; verinIndexedRoot[p_,i_Integer] := {Expand[p],i}; '
            f'cs = First[ToExpression[{_quote(values)}]]; '
            'ok = ListQ[cs] && Sort[cs] === Sort[expected]; '
            'detail = If[ok, "exact full root fibres agree", "roots or multiplicities differ"];')
    if kind == "solutions" and "solution_graph" in item:
        listed = _solution_code(verin["result"])
        if "verinIndexedRoot[" in listed:
            return item["setup"], _complete_solution_graph(item, listed)
    proof = independent_check(kind, item, verin)
    return (item["setup"], proof) if proof is not None else None


def check_code(kind: str, item: dict, verin: dict) -> str:
    """Wolfram code setting `ok` and `detail` for measured result `r`."""
    if verin.get("error"):
        return 'ok = Missing["verin failed"]; detail = "Verin did not answer";'
    point = item.get("point") or {}
    rules = "{" + ", ".join(f"{k} -> {v}" for k, v in point.items()) + "}"
    if kind == "simplify":
        from mathematica_simplify import sweep_check_code

        return sweep_check_code(item["simplify_case"], verin)
    try:
        if kind in EXACT_MATRIX_CHECKS:
            return exact_check(kind, verin)
        if kind == "matrix_algebraic_spectrum":
            # A tuple preserves multiplicity; the root decoder supplies the
            # engine's exact index order, not Wolfram's index order.
            roots = ", ".join(verin["result"].split("; "))
            listed = _solution_code(f"FiniteSet(Tuple({roots}))")
            return (_VERIN_ROOT_ORDER + f"cs = Catch[First[ToExpression[{_quote(listed)}]], verinRootOrderFailure]; "
                    "es = Sort[RootReduce /@ expected]; "
                    "ok = VectorQ[cs, NumericQ] && VectorQ[r, NumericQ] && "
                    "Sort[RootReduce /@ cs] === es && Sort[RootReduce /@ r] === es; "
                    'detail = If[ok, "identical exact eigenvalue multisets", "eigenvalues or multiplicities differ"];')
        if kind in ("fingerprint", "fingerprint_unit"):
            fc = to_wolfram(verin["fingerprint"])
            same = "fm === fc || MemberQ[{-1}, Together[fm / fc]]" if kind == "fingerprint_unit" else "fm === fc"
            return (f"fm = Expand[r /. {rules}]; fc = Expand[ToExpression[{_quote(fc)}]]; "
                    f"ok = TrueQ[{same}]; "
                    f"detail = If[ok, \"equal at the point\", \"differs at the point\"];")
        if kind == "solutions":
            listed = _solution_code(verin["result"])
            indexed = "verinIndexedRoot[" in listed
            if indexed and "solution_graph" in item:
                # The graph witness proves the returned set independently.
                # A newly timed Solve must also have produced a finite answer
                # with the expected number of fully specified tuples.
                return _complete_solution_graph(item, listed) + """
ms = If[ListQ[r], (vs /. # &) /@ r, $Failed];
reference = ListQ[ms] && Length[ms] === Length[expected] &&
  AllTrue[ms, VectorQ[#, NumericQ] && Length[#] === Length[vs] &];
If[!TrueQ[reference], ok = False; detail = "Mathematica did not return the expected finite cardinality"];
"""
            root_order = _VERIN_ROOT_ORDER if indexed else ""
            return (root_order + f"cs = Catch[ToExpression[{_quote(listed)}], verinRootOrderFailure]; "
                    "ms = (vs /. # &) /@ r; "
                    "ok = ListQ[cs] && ListQ[ms] && Dimensions[cs] === Dimensions[ms] && "
                    "AllTrue[Join[cs, ms], VectorQ[#, NumericQ] && Length[#] === Length[vs] &] && "
                    "Sort[Map[RootReduce, cs, {2}]] === Sort[Map[RootReduce, ms, {2}]]; "
                    'detail = If[ok, "identical exact solution sets", "solution values or cardinality differ"];')
        if kind == "exact_polynomial_linear_solve":
            answer = json.loads(verin["result"])
            nonzeros = answer["nonzeros"]
            if len(nonzeros) != 1 or nonzeros[0] is None:
                raise ValueError("expected one nonzero determinant condition")
            left, right = map(to_wolfram, nonzeros[0])
            matrix = to_wolfram(answer["matrix"])
            return (f"c = ToExpression[{_quote(matrix)}]; "
                    f"condition = ToExpression[{_quote(f'({left})-({right})')}]; "
                    "unit = Together[condition/Det[m]]; "
                    "zero[z_] := AllTrue[Flatten[z], Together[#] === 0 &]; "
                    "valid[z_] := Dimensions[z] === Dimensions[b] && FreeQ[z, _Real] && "
                    "zero[m . z - b]; "
                    "ok = TrueQ[MatchQ[unit, _Integer | _Rational] && unit =!= 0 && "
                    "valid[r] && valid[c] && zero[r-c]]; "
                    'detail = If[ok, "same full solution and determinant domain", '
                    '"solution or determinant domain differs"];')
        if kind == "series_exact_cutoff":
            terms, cutoff = map(to_wolfram, verin["result"].split("; "))
            expected = item["cutoff"]
            return (f"c = ToExpression[{_quote(terms)}]; "
                    f"ok = TrueQ[Head[r] === SeriesData && r[[5]]/r[[6]] === {expected} && "
                    f"ToExpression[{_quote(cutoff)}] + 1 === {expected} && Expand[Normal[r]-c] === 0]; "
                    'detail = If[ok, "same terms and cutoff", "different terms or cutoff"];')
        c = to_wolfram(verin["result"])
        if kind == "planted_polynomial_gcd":
            variable, degree = item["leading_monomial"]
            return (f"c = ToExpression[{_quote(c)}]; "
                    f"valid[gcd_] := With[{{unit = Coefficient[gcd, {variable}, {degree}]}}, "
                    "MatchQ[unit, _Integer | _Rational] && unit =!= 0 && Expand[gcd - unit*g] === 0]; "
                    "ok = TrueQ[valid[r] && valid[c]]; "
                    'detail = If[ok, "same planted divisor up to a unit", "different complete divisor"];')
        if kind == "exact_rational_value":
            return (f"c = ToExpression[{_quote(c)}]; "
                    "ok = MatchQ[r, _Integer | _Rational] && SameQ[r, c]; "
                    'detail = If[ok, "same exact rational value", "different or non-rational result"];')
        if kind == "exact_polynomial_value":
            return (f"c = ToExpression[{_quote(c)}]; "
                    "valid[p_] := PolynomialQ[p, y] && "
                    "AllTrue[CoefficientList[p, y], MatchQ[#, _Integer | _Rational] &]; "
                    "ok = TrueQ[valid[r] && valid[c] && Expand[r - c] === 0]; "
                    'detail = If[ok, "same exact polynomial", "different or non-polynomial result"];')
        if kind == "quadratic_extension_factors":
            count = item["factor_count"]
            return (f"c = ToExpression[{_quote(c)}]; "
                    "linearSplit[p_] := Module[{fs = If[Head[p] === Times, List @@ p, {p}]}, "
                    f"Length[fs] === {count} && AllTrue[fs, PolynomialQ[#, x] && Exponent[#, x] === 1 &] && "
                    "AllTrue[CoefficientList[Expand[p-f], x], RootReduce[#] === 0 &]]; "
                    "ok = False; "
                    'detail = Which[!TrueQ[linearSplit[r]], "reference did not return the complete split", '
                    'TrueQ[linearSplit[c]], "reference split checked; Verin has no explicit field selection", '
                    'True, "reference split checked; rational result is not the extension factorization"];')
        if kind in ("exact_determinant", "exact_inverse"):
            valid = "r === c"
            if kind == "exact_inverse":
                valid += " && Dimensions[c] === Dimensions[m]"
            return (f"c = ToExpression[{_quote(c)}]; ok = TrueQ[{valid}]; "
                    'detail = If[ok, "same exact result", "different exact results"];')
        if kind == "partial_fractions":
            # On the split linear ladder, canonical expressions agree term
            # for term; an equivalent but undecomposed rational function fails.
            return (f"c = ToExpression[{_quote(c)}]; ok = SameQ[r, c]; "
                    'detail = If[ok, "identical partial fractions", "different partial fractions"];')
        if kind == "factors":
            return (f"c = ToExpression[{_quote(c)}]; "
                    "degT[b_] := Exponent[Expand[b /. Thread[Variables[b] -> tt*Variables[b]]], tt]; "
                    "fl[e_] := Sort@DeleteCases[Replace[If[Head[e] === Times, List @@ e, {e}], "
                    "{Power[b_, k_Integer] :> {degT[b], k}, b_ :> {degT[b], 1}}, {1}], {0, _}]; "
                    f"ok = fl[r] === fl[c] && Expand[(r - c) /. {rules}] === 0; "
                    "detail = ToString[{fl[r], fl[c]}];")
        if kind == "groebner":
            listed = "{" + c.replace(";", ",") + "}"
            return (f"c = ToExpression[{_quote(listed)}]; "
                    f"nb[b_] := Sort[Expand[# / CoefficientRules[#, vs, {item['order']}][[1, 2]]] & /@ b]; "
                    "ok = nb[r] === nb[c]; detail = ToString[{Length[r], Length[c]}];")
        if kind == "antiderivative_log_power":
            return (f"c = ToExpression[{_quote(c)}]; "
                    "valid[g_] := FreeQ[g, Integrate] && "
                    "TrueQ[FullSimplify[Expand[D[g, x] - f], x > 0] === 0]; "
                    "{okm, okc} = {valid[r], valid[c]}; ok = okm && okc; "
                    'detail = "exact derivative on x > 0: Mathematica " <> ToString[okm] '
                    '<> ", Verin " <> ToString[okc];')
        if kind == "antiderivative":
            return (f"c = ToExpression[{_quote(c)}]; "
                    "valid[g_] := FreeQ[g, Integrate] && AllTrue[{7/3, 29/7}, "
                    "verinNumericZero[(D[g, x] - f) /. x -> #] &]; "
                    "{okm, okc} = {valid[r], valid[c]}; ok = okm && okc; "
                    "detail = \"mathematica valid: \" <> ToString[okm] <> \", verin valid: \" <> ToString[okc];")
        if kind == "series":
            return (f"c = ToExpression[{_quote(c)}]; ok = Expand[Normal[r] - c] === 0; "
                    "detail = If[ok, \"same terms\", \"different terms\"];")
        if kind == "equal":
            return (f"c = ToExpression[{_quote(c)}]; ok = r === c || TrueQ[Simplify[r - c] == 0]; "
                    "detail = ToString[{r, c}, InputForm];")
    except (ValueError, KeyError, IndexError) as error:
        return f"ok = Missing[\"untranslated\"]; detail = {_quote(str(error))};"
    raise ValueError(f"unknown check {kind}")
