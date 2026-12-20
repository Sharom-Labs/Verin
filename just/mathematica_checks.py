"""Comparing Mathematica's answer with Verin's, in the kernel, after the
measured calls. Each check is Wolfram code that reads the measured result
`r` and sets `ok` (True, False) and `detail` (text).

- fingerprint: both results evaluated exactly at the same rational point
  must be identical (Verin evaluates its own result in its process).
- fingerprint_unit: the same up to a sign (gcds).
- factors: the same multiset of (total degree, multiplicity) of the
  non-constant factors, and the products agree at the point.
- groebner: the same reduced basis once each element is made monic.
- antiderivative: each side's result differentiates back to the integrand
  (numerically, 40 digits, at two points); antiderivatives may differ by a
  constant.
- antiderivative_log_power: exact derivative residual on x > 0; high-degree
  logarithm polynomials suffer catastrophic cancellation at fixed precision.
- series: the same polynomial part.
- solutions: the same number of solutions, each of Mathematica's
  numerically equal to one of Verin's.
- equal: the same value (limits).
"""

import json

from mathematica_verin import to_wolfram


def _quote(text: str) -> str:
    return json.dumps(text)


def _finite_set(result: str) -> str:
    result = result.replace('Expression.parse("FiniteSet")(', "FiniteSet(")
    start = result.find("FiniteSet(")
    if start < 0:
        raise ValueError("no FiniteSet in the solution")
    depth = 0
    for index in range(start + len("FiniteSet"), len(result)):
        depth += {"(": 1, ")": -1}.get(result[index], 0)
        if depth == 0:
            return result[start:index + 1]
    raise ValueError("unbalanced solution")


def check_code(kind: str, item: dict, verin: dict) -> str:
    """Wolfram code setting `ok` and `detail` for measured result `r`."""
    if verin.get("error"):
        return 'ok = Missing["verin failed"]; detail = "Verin did not answer";'
    point = item.get("point") or {}
    rules = "{" + ", ".join(f"{k} -> {v}" for k, v in point.items()) + "}"
    try:
        if kind in ("fingerprint", "fingerprint_unit"):
            fc = to_wolfram(verin["fingerprint"])
            same = "fm === fc || MemberQ[{-1}, Together[fm / fc]]" if kind == "fingerprint_unit" else "fm === fc"
            return (f"fm = Expand[r /. {rules}]; fc = Expand[ToExpression[{_quote(fc)}]]; "
                    f"ok = TrueQ[{same}]; "
                    f"detail = If[ok, \"equal at the point\", \"differs at the point\"];")
        if kind == "solutions":
            listed = to_wolfram(_finite_set(verin["result"]))
            return (f"cs = N[ToExpression[{_quote(listed)}], 30]; ms = N[vs /. r, 30]; "
                    "ok = Length[cs] == Length[ms] && AllTrue[ms, Function[s, "
                    "AnyTrue[cs, Norm[s - #] < 10^-20 &]]]; "
                    "detail = ToString[{Length[ms], Length[cs]}];")
        c = to_wolfram(verin["result"])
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
