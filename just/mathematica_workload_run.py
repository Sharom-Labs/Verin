"""The workload table of `just bench-mathematica workloads`: Verin's
benchmark workloads that translate faithfully (`mathematica_workloads`),
measured on both sides and checked against each other.

Verin runs in the harness's own child mode (`verin-benchmarks child`,
release): the same measured region, floor, and warm-up as `just bench`.
Mathematica runs one persistent kernel; every item is set up,
warmed up once, then measured after `ClearSystemCache[]` each time.
Workloads sharing a program share one measurement.
"""

import json
import re
import subprocess
import statistics
from pathlib import Path

import mathematica_verin as verin
import mathematica_kernel as kernel
from mathematica_checks import _finite_set, _quote
from mathematica_workloads import translate, why_untranslated

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "target" / "release" / "verin-benchmarks"


def definitions() -> list[dict]:
    workloads = []
    for path in sorted((ROOT / "benchmarks" / "workloads").glob("*.json")):
        for workload in json.loads(path.read_text(encoding="utf-8"))["workloads"]:
            workload["file"] = path.name
            workloads.append(workload)
    return workloads


def run_verin(ids: list[str], repeats: int) -> dict:
    """Per id: instruction samples (floor subtracted), wall times, result."""
    kernel.wait_until_quiet()
    completed = subprocess.run(
        kernel.low_priority([str(HARNESS), "child", str(repeats), *ids]),
        capture_output=True, text=True, check=True,
        env=dict(kernel.bench_environment(), VERIN_CACHE="off", VERIN_BENCH_THREADS="1",
                 VERIN_MATHEMATICA_WITNESS="1"),
    )
    lines = [json.loads(line) for line in completed.stdout.splitlines() if line.strip()]
    floor = lines[0]["floor"]
    floor_counts = [s["instructions"] for s in floor if s["instructions"] is not None]
    floor_instructions = statistics.median(floor_counts) if floor_counts else None
    results = {}
    for line in lines[1:]:
        samples = [
            {"instructions": max(0, sample["instructions"] - floor_instructions)
             if sample["instructions"] is not None and floor_instructions is not None else None,
             "seconds": sample["wall_nanoseconds"] / 1e9}
            for sample in line.get("samples", [])
        ]
        results[line["id"]] = {"samples": samples, "result": line.get("result"), "error": line.get("error")}
    return results


def result_parts(text: str) -> list[str]:
    """A one-line result split into its parts, without conditions or pivots."""
    text = re.sub(r"; pivots [\d, ]*$", "", text)
    parts, depth, start = [], 0, 0
    for index, ch in enumerate(text):
        depth += {"(": 1, ")": -1}.get(ch, 0)
        if depth == 0 and text.startswith("; ", index):
            parts.append(text[start:index])
            start = index + 2
    parts.append(text[start:])
    return [re.sub(r"  \(.*\)$", "", part) for part in parts]


def to_code(parts: list[str]) -> list[str]:
    reply = verin.run({"operation": "code", "expressions": parts, "repeats": 1, "warm_up": False}, 120)
    if reply.get("error"):
        raise ValueError(str(reply["error"])[:200])
    return [p for p in result_parts(reply["result"])]


def _pretty_wolfram(text: str) -> str:
    """Restricted pretty forms emitted by the benchmark programs."""
    text = text.translate(str.maketrans({"·": "*", "−": "-", "ℯ": "E", "ⅈ": "I",
                                        "ν": "nu", "γ": "gamma", "ω": "omega", "μ": "mu"}))
    text = text.replace("∞", "oo").replace("≠", "!=").replace("∧", "&").replace("∨", "|")
    text = re.sub(r"(?<![!<>=])=(?!=)", "==", text)
    text = text.translate(str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789"))
    powers = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹⁻", "0123456789-")
    text = re.sub(r"[⁻⁰¹²³⁴⁵⁶⁷⁸⁹]+", lambda m: "^(" + m[0].translate(powers) + ")", text)
    return verin.to_wolfram(text)


def _printed_tex(text: str) -> str:
    """Decode the restricted Verin LaTeX of the printing corpus."""
    if text.startswith(r"\begin{pmatrix}") and text.endswith(r"\end{pmatrix}"):
        inner = text.removeprefix(r"\begin{pmatrix}").removesuffix(r"\end{pmatrix}")
        return "{" + ",".join("{" + ",".join(_printed_tex(x) for x in row.split("&")) + "}"
                             for row in inner.split(r"\\")) + "}"
    text = text.strip().replace(r"\left", "").replace(r"\right", "")
    text = text.replace(r"\log", "log").replace(r"\arctan", "arctan")
    text = re.sub(r"\^\{(\d+)\}", r"^(\1)", text)
    if "\\" in text or "{" in text or "}" in text:
        raise ValueError("unsupported LaTeX in printer check")
    text = re.sub(r"(?<=[0-9xy)]) +(?=[xy])", "*", text)
    return _pretty_wolfram(text.replace("arctan(x=", "arctan(").replace(", y=", ","))


def _solution_set(text: str) -> str:
    if not text.startswith("solution(") or not text.endswith(")"):
        raise ValueError("expected a solution with an explicit set")
    level, separators = 0, []
    for i, token in enumerate(text[len("solution("):-1], len("solution(")):
        level += {"(": 1, ")": -1}.get(token, 0)
        if token == "," and level == 0:
            separators.append(i)
    if level or len(separators) != 2:
        raise ValueError("expected equations, variables and set")
    printed = text[separators[1]+1:-1].replace("ImageSet(", "verinImageSet(").replace("√(", "sqrt(")
    return _pretty_wolfram(re.sub(r"√(\d+)", r"sqrt(\1)", printed))


def _conditional_solutions(verin_result: str, *, cubic_fit: bool = False) -> str:
    answer = _solution_set(verin_result)
    comparison = 'TrueQ[Reduce[Xor[r, got], Join[vs, ps], as] === False]'
    success = "same solution condition, including exceptional parameters"
    if cubic_fit:
        # In each open order cell and on its boundaries, keep the four
        # data values and all unknowns symbolic; no numerical root pairing.
        comparison = ("And @@ Table[With[{at = Thread[{x0,x1} -> cell]}, "
                      "TrueQ[Reduce[Xor[r /. at, got /. at], Join[vs, Drop[ps,2]], Reals] === False]], "
                      "{cell, {{-3,-2},{-2,-3},{-2,-2},{-1,0},{-1,2},{0,-1},{0,0},{0,1},"
                      "{1,-2},{1,0},{2,3},{3,2},{2,2}}}]")
        success = "same solution condition in all 13 sampled order cells"
    return (f"cs = ToExpression[{_quote(answer)}]; "
            "Module[{lower, branches, got}, "
            "lower[z_List] := Or @@ (And @@ Thread[vs == Flatten[{#}]] & /@ z); "
            # Each free parameter is also a coordinate of the tuple. Rename
            # it to the corresponding unknown before comparing the graph.
            "lower[verinImageSet[v_, pars__]] := Module[{coords = Flatten[{v}], slots}, "
            "slots = (Flatten[Position[coords, #, {1}]] & /@ {pars}); "
            "If[Length[coords] != Length[vs] || !AllTrue[slots, Length[#] == 1 &], Return[$Failed]]; "
            "And @@ Thread[vs == (coords /. Thread[{pars} -> (vs[[First[#]]] & /@ slots)])]]; "
            "branches[verinPiecewise[pairs__List]] := Module[{xs = {pairs}, prior = True, tests = {}, part}, "
            "Do[part = lower[First[br]]; If[part === $Failed, Return[$Failed]]; "
            "AppendTo[tests, prior && Last[br] && part]; prior = prior && !Last[br], {br, xs}]; Or @@ tests]; "
            "branches[z_] := lower[z]; got = branches[cs]; "
            f"ok = FreeQ[got, lower | $Failed] && {comparison}; "
            f'detail = If[ok, "{success}", "solution conditions not equivalent"]];')


def _matrix_answer(kind: str, text: str) -> str:
    # Do not use result_parts: it drops the condition, which is part of the
    # answer for a symbolic inverse or solve. These fixtures use det != 0.
    matrix, separator, guard = text.partition("  (")
    parts = [matrix]
    if separator:
        if not guard.endswith(" ≠ 0)"):
            raise ValueError("expected a nonzero determinant condition")
        parts.append(guard.removesuffix(" ≠ 0)"))
    lowered = [verin.to_wolfram(part) for part in to_code(parts)]
    if len(lowered) != len(parts):
        raise ValueError("expected one matrix and, if present, one determinant")
    condition = (f"zero[ToExpression[{_quote(lowered[1])}] - det]" if separator
                 else "NumberQ[det] && det =!= 0")
    if kind == "matrix_inverse":
        equations = ("Dimensions[cv] === Dimensions[r] === Dimensions[m] && zero[cv - r] && "
                     "zero[m . cv - IdentityMatrix[Length[m]]] && "
                     "zero[cv . m - IdentityMatrix[Length[m]]]")
    else:
        # Verin returns a one-column matrix; LinearSolve with a vector RHS
        # returns a vector. Check shape before comparing and multiplying.
        equations = ("Dimensions[cv] === {Length[b], 1} && "
                     "Dimensions[r] === {Length[b]} && "
                     "zero[Flatten[cv] - r] && zero[m . Flatten[cv] - b]")
    return (f'Module[{{cv = ToExpression[{_quote(lowered[0])}], det = Det[m], zero}}, '
            'zero[e_] := AllTrue[Flatten[{e}], Together[#] === 0 &]; '
            f'ok = MatrixQ[cv] && ({condition}) && {equations}; '
            'detail = If[ok, "exact entries, equations, and determinant condition agree", '
            '"matrix shape, entries, equations, or determinant condition differ"]];')


def check_code(kind: str, verin_result: str | None) -> str:
    valid = ("valid[f_, g_] := FreeQ[g, Integrate] && "
             "TrueQ[FullSimplify[D[g,x] - f, Element[x, Reals]] === 0];")
    if kind == "enclosure":
        try:
            bounds = json.loads(verin_result or "null")
            if not isinstance(bounds, list) or len(bounds) not in (1, 2) or not all(
                isinstance(part, list) and len(part) == 2 and all(
                    isinstance(x, str) and re.fullmatch(r"-?\d+(?:/\d+)?", x) for x in part
                ) for part in bounds
            ):
                raise ValueError("expected one or two exact endpoint pairs")
        except ValueError as error:
            return f'ok = False; detail = {_quote(str(error))};'
        pairs = "{" + ",".join("{" + ",".join(pair) + "}" for pair in bounds) + "}"
        parts = "{Re[z]}" if len(bounds) == 1 else "{Re[z],Im[z]}"
        real = " && TrueQ[Im[z] == 0]" if len(bounds) == 1 else ""
        return (f"Module[{{z = N[f, p + 40], bounds = {pairs}}}, "
                "ok = NumericQ[r] && Precision[r] >= p - 2 && "
                f"TrueQ[Abs[r-z] <= Max[1, Abs[z]] 10^(2-p)]{real} && "
                f"And @@ MapThread[TrueQ[#2[[1]] <= Rationalize[#1, 0] <= #2[[2]]] &, {{{parts}, bounds}}]]; "
                'detail = If[ok, "requested digits agree; independent value lies in the Verin enclosure", "precision or enclosure disagrees"];')
    if kind == "definite_rate_cases":
        if verin_result not in ("complete in both rate cases", "complete in all rate cases"):
            return 'ok = False; detail = "Verin did not verify every rate case";'
        return ('ok = FreeQ[r, Integrate] && And @@ MapThread[TrueQ[FullSimplify[(r /. #1) - #2] === 0] &, {ps, e}]; '
                'detail = If[ok, "same exact rate specializations", "rate specialization differs"];')
    if kind == "quadratic_antiderivative":
        match = re.fullmatch(
            r"Piecewise\(\((.+), b = 0\), \((.+), a = 0\), otherwise=\((.+)  "
            r"\(¬\((.+) ∈ NonpositiveReals\), ¬\((.+) ∈ NonpositiveReals\)\)\)\)",
            verin_result or "",
        )
        if not match:
            return 'ok = False; detail = "expected the two exceptional branches and both log guards";'
        try:
            code = _pretty_wolfram("(" + ",".join(match.groups()).replace("√(", "sqrt(") + ")")
        except ValueError as error:
            return f'ok = False; detail = {_quote(str(error))};'
        return (f"cs = ToExpression[{_quote(code)}]; "
                "ok = Length[r] == 3 && Length[cs] == 5 && FreeQ[r, Integrate] "
                "&& Sort[DeleteDuplicates[Cases[cs[[3]], Log[z_] :> z, Infinity]]] === Sort[cs[[4;;5]]] "
                "&& And @@ MapThread[TrueQ[Together[D[#1,x] - #2] === 0] &, {r,fs}] "
                "&& And @@ MapThread[TrueQ[Together[D[#1,x] - #2] === 0] &, {cs[[;;3]],fs}]; "
                'detail = If[ok, "exact derivatives on all coefficient branches; both log guards checked", '
                '"primitive or log guards differ"];')
    if kind == "checked_primitives":
        if verin_result == "complete, checked derivative":
            count = 1
        elif match := re.fullmatch(r"(\d+) complete, exact derivative", verin_result or ""):
            count = int(match[1])
        else:
            return 'ok = False; detail = "no independently verified Verin primitive";'
        return (f"ok = Length[fs] == Length[r] == {count} && "
                "And @@ MapThread[Function[{input, primitive}, FreeQ[primitive, Integrate] && "
                "TrueQ[FullSimplify[D[primitive, x] - input, as] === 0]], {fs, r}]; "
                'detail = If[ok, "both checked against the shared derivative", "exact derivative check did not pass"];')
    if verin_result is None:
        return 'ok = Missing["no Verin result"]; detail = "";'
    if kind in ("matrix_inverse", "matrix_linear_solve"):
        try:
            return _matrix_answer(kind, verin_result)
        except ValueError as error:
            return f'ok = False; detail = {_quote(str(error))};'
    if kind in ("conditional_solutions", "cubic_fit_solutions", "series_value", "puiseux_series_value", "guarded_series_value", "limit_values"):
        try:
            if kind in ("conditional_solutions", "cubic_fit_solutions"):
                return _conditional_solutions(verin_result, cubic_fit=kind == "cubic_fit_solutions")
            if kind in ("series_value", "puiseux_series_value", "guarded_series_value"):
                series_text, _, guards = verin_result.partition("  (")
                guarded = kind == "guarded_series_value"
                if guarded != bool(guards) or (guards and not guards.endswith(")")):
                    raise ValueError("unexpected or missing series guard")
                order = re.search(r"(?: \+ )?O\((.+)\)$", series_text)
                if not order:
                    raise ValueError("Verin did not report the series order")
                polynomial = _pretty_wolfram(series_text[:order.start()] or "0")
                exponent = _pretty_wolfram(order[1]).replace("a^", "") if order[1] != "a" else "1"
                if not re.fullmatch(r"[0-9/()]+", exponent):
                    raise ValueError("invalid Verin series order")
                degree = exponent
                domain = "True"
                setup = f"cs = ToExpression[{_quote(polynomial)}]; "
                extra = ""
                if guarded:
                    setup += f"cv = ToExpression[{_quote(_pretty_wolfram(guards[:-1]))}]; "
                    extra = " && TrueQ[FullSimplify[Equivalent[cv, as]]]"
                    domain = "as"
                if kind == "puiseux_series_value":
                    setup += "cs = FullSimplify[cs /. a -> t^15, t > 0]; "
                    degree = f"15*({degree})"
                    domain = "t > 0"
                return (setup + f"ok = Head[r] === SeriesData && TrueQ[r[[5]]/r[[6]] == {degree}]{extra} "
                        f"&& TrueQ[FullSimplify[Expand[Normal[r] - cs], {domain}] === 0]; "
                        'detail = If[ok, "same terms and order", "series terms or order differ"];')
            limits = "{" + ", ".join(_pretty_wolfram(part) for part in result_parts(verin_result)) + "}"
            return (f"cs = ToExpression[{_quote(limits)}]; "
                    "ok = FreeQ[r, Limit | Indeterminate] && Length[cs] == Length[r] && "
                    "And @@ MapThread[#1 === #2 || TrueQ[FullSimplify[#1 == #2]] &, {r, cs}]; "
                    'detail = If[ok, "all limits agree", "at least one limit differs or remains unevaluated"];')
        except ValueError as error:
            return f'ok = False; detail = {_quote(str(error))};'
    if kind == "sampled_linear_solve":
        # One-line printing preserves undefined functions such as q1(t),
        # but the generic text parser does not declare them on re-entry.
        parts = result_parts(verin_result)
        if len(parts) != 1:
            return 'ok = False; detail = "expected one solution matrix";'
        text = parts[0].replace("·", "*").replace("−", "-")
        powers = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹⁻", "0123456789-")
        text = re.sub(r"[⁻⁰¹²³⁴⁵⁶⁷⁸⁹]+", lambda m: "^(" + m[0].translate(powers) + ")", text)
        try:
            code = verin.to_wolfram(text)
        except ValueError as error:
            return f'ok = False; detail = {_quote(str(error))};'
        load = f"verinWorkloadAnswer = ToExpression[{_quote(code)}]; "
        return load + ("ok = AllTrue[ps, Function[rules, With[{a = m /. rules, rhs = b /. rules, "
                       "vc = Flatten[verinWorkloadAnswer /. rules], mc = TrigExpand[Flatten[r /. rules]]}, "
                       "Det[a] != 0 && Together[vc - mc] === ConstantArray[0, Length[b]] && "
                       "Together[a . vc - rhs] === ConstantArray[0, Length[b]]]]]; "
                       "detail = If[ok, \"agree and solve the equations at all three exact points\", \"sample mismatch\"];")
    if kind in ("printed_input", "printed_tex"):
        try:
            if kind == "printed_input":
                converted = _pretty_wolfram(verin_result.replace("arctan(x=", "arctan(").replace(", y=", ","))
                read = 'Quiet[Check[ToExpression[r, InputForm], $Failed]]'
            else:
                converted = _printed_tex(verin_result)
                read = 'Quiet[Check[ToExpression[r, TeXForm], $Failed]]'
                # The general TeX importer stops at modest nesting depth.
                # This corpus only emits these two applications and x.
                if converted.startswith(("Log[", "ArcTan[")):
                    read = r'''Module[{input},
                        input = StringReplace[StringReplace[r, {"\\left" -> "", "\\right" -> ""}],
                          {"\\log (" -> "Log[", "\\tan ^{-1}(" -> "ArcTan[", ")" -> "]"}];
                        If[StringMatchQ[StringReplace[input, {"Log[" -> "[", "ArcTan[" -> "["}],
                          (WhitespaceCharacter | "[" | "]" | "," | "x")..],
                          Quiet[Check[ToExpression[input, InputForm], $Failed]], $Failed]]'''
                if converted.startswith("{{"):
                    # The kernel imports TeX arrays as document cells rather
                    # than lists. Read the exact entries and retain row shape.
                    read = r'''Module[{arrays},
                        arrays = StringCases[r, StartOfString ~~ "\\left(" ~~ Whitespace ~~
                          "\\begin{array}{" ~~ ("c"..) ~~ "}" ~~ (body : Shortest[__]) ~~
                          "\\end{array}" ~~ Whitespace ~~ "\\right)" ~~ EndOfString :> body];
                        If[Length[arrays] != 1, $Failed,
                          Map[Quiet[Check[ToExpression[StringTrim[#], TeXForm], $Failed]] &,
                            StringSplit[#, "&"] & /@ Select[StringSplit[First[arrays], "\\\\"],
                              StringTrim[#] != "" &], {2}]]] '''
        except ValueError as error:
            return f'ok = False; detail = {_quote(str(error))};'
        return (f'cv = ToExpression[{_quote(converted)}]; cs = {read}; '
                'ok = StringQ[r] && cs =!= $Failed && cv === f && cs === f; '
                'detail = If[ok, "both print the input expression", "output did not round-trip"];')
    if kind in ("nilpotent_conditions", "exact_finite_solutions"):
        try:
            if kind == "exact_finite_solutions":
                code = _solution_set(verin_result)
                return (f"cs = ToExpression[{_quote(code)}]; cs = Flatten[{{#}}] & /@ cs; ms = vs /. r; "
                        "ok = MatrixQ[cs] && MatrixQ[ms] && Dimensions[cs] === Dimensions[ms] && "
                        "Sort[RootReduce[cs]] === Sort[RootReduce[ms]]; "
                        'detail = If[ok, "identical exact solution sets", "solution values or cardinality differ"];')
            code = _pretty_wolfram(verin_result)
        except ValueError as error:
            return f'ok = False; detail = {_quote(str(error))};'
        return (f"cs = ToExpression[{_quote(code)}]; "
                "ok = TrueQ[Reduce[Xor[And @@ Thread[r == ConstantArray[0, Length[r]]], cs], {x,y,z}, Complexes] === False]; "
                'detail = If[ok, "equivalent conditions over the complexes", "nilpotence conditions differ"];')
    if kind == "gait_fingerprint":
        try:
            # Here the bars are unnested real absolute values. Do not use
            # this lowering for the general pretty grammar (where | is Or).
            expression = re.sub(r"\|([^|]+)\|", r"abs(\1)", verin_result)
            if "|" in expression:
                raise ValueError("unbalanced absolute values in the Jacobian")
            code = _pretty_wolfram(expression)
        except ValueError as error:
            return f'ok = False; detail = {_quote(str(error))};'
        return (f'cv = ToExpression[{_quote(code)}]; '
                'ok = Dimensions[r] === Dimensions[cv] && Dimensions[r] === {18,42} && '
                'Module[{names, angles, point, entries, left, right}, '
                'names = Sort[DeleteDuplicates[Cases[f, _Symbol, {0,Infinity}]]]; '
                'angles = Select[names, StringMatchQ[SymbolName[#], "q" ~~ ("a"|"b"|"c"|"d"|"e"|"f"|"g") ~~ ("i"|"p")] &]; '
                'point[k_] := Join[{qayi -> If[k==2,-1009,1009]}, '
                'MapIndexed[#1 -> (Mod[First[#2]+k,7]*Pi/2 + If[k==3,Pi/6,0]) &, angles], '
                'MapIndexed[#1 -> (1+Mod[First[#2]*k,17])/13 &, names]]; '
                'entries[j_, k_] := Flatten[j /. point[k]]; '
                'And @@ Table[left = entries[r,k]; right = entries[cv,k]; '
                'FreeQ[{left,right}, Indeterminate | ComplexInfinity | DirectedInfinity[_]] && '
                'And @@ MapThread[Function[{a0,b0}, a0 === b0 || TrueQ[FullSimplify[a0-b0] === 0]], {left,right}], '
                '{k,1,3}]]; '
                'detail = If[ok, "all 756 entries agree at three exact real points", "Jacobian entries or domain disagree"];')
    if kind in ("structural_values", "lifted_values", "symbol_set"):
        parts = result_parts(verin_result)
        try:
            if kind == "lifted_values":
                definitions = []
                for pair in parts[:-1]:
                    name, _, value = pair.partition(" = ")
                    if not re.fullmatch(r"_\d+", name) or not value:
                        raise ValueError("expected temporary bindings followed by a result")
                    definitions.append(_pretty_wolfram(name) + "->" + _pretty_wolfram(value))
                body = _pretty_wolfram(parts[-1])
                code = "{" + body + ",{" + ",".join(definitions) + "}}"
            elif kind == "symbol_set":
                code = "{" + ",".join(_pretty_wolfram(part.strip()) for part in verin_result.split(",")) + "}"
            else:
                code = ",".join(_pretty_wolfram(part) for part in parts)
                code = "{" + code + "}" if len(parts) != 1 else code
        except ValueError as error:
            return f'ok = False; detail = {_quote(str(error))};'
        load = f"cv = ToExpression[{_quote(code)}]; "
        if kind == "symbol_set":
            return load + 'ok = Sort[r] === Sort[cv]; detail = "compare exact symbol sets";'
        eq = ('same[u_,v_] := ListQ[u] === ListQ[v] && If[ListQ[u], Length[u] == Length[v] '
              '&& And @@ MapThread[same,{u,v}], TrueQ[Together[TrigExpand[u-v]] === 0] '
              '|| TrueQ[FullSimplify[u == v]]]; ')
        if kind == "lifted_values":
            return load + eq + ('cs = Fold[ReplaceAll, r[[1]], Reverse[r[[2]]]]; '
                                'cv = Fold[ReplaceAll, cv[[1]], Reverse[cv[[2]]]]; '
                                'ok = same[cs,f] && same[cv,f]; detail = "check by inlining all temporaries";')
        return load + eq + 'ok = same[r,cv]; detail = "compare every entry";'
    if kind == "zero_entries":
        return ('ok = r === ConstantArray[0,25]; detail = "all 25 entries zero";'
                if verin_result == "25 entries, 25 zero" else 'ok = False; detail = "Verin entry check failed";')
    if kind == "known_gcd":
        return ('ok = MemberQ[{1,-1}, Cancel[r/e]]; detail = "same exact gcd up to sign";'
                if verin_result == "verified gcd" else 'ok = False; detail = "Verin gcd check failed";')
    if kind == "boolean_vector":
        bits = verin_result.split()
        if len(bits) != 2 or not all(x in ("true", "false") for x in bits):
            return 'ok = False; detail = "Verin did not report both comparisons";'
        return 'ok = r === {' + ','.join(x.title() for x in bits) + '}; detail = ToString[r];'
    if kind == "polynomial_values":
        parts = result_parts(verin_result)
        try:
            code = ",".join(_pretty_wolfram(part) for part in parts)
        except ValueError as error:
            return f'ok = False; detail = {_quote(str(error))};'
        return (f"cs = ToExpression[{_quote('{' + code + '}')}]; cv = If[ListQ[r], r, {{r}}]; "
                "ok = Length[cv] == Length[cs] && And @@ MapThread[Expand[#1-#2] === 0 &, {cv,cs}]; "
                'detail = If[ok, "all polynomials agree exactly", "at least one polynomial differs"];')
    if kind == "null_space" and not verin_result:
        return 'ok = r === {}; detail = "compare the empty null space basis";'
    if verin_result in ("false", "true", "Truth.false", "Truth.true"):
        expected = "True" if verin_result.endswith("true") else "False"
        return f'ok = r === {expected}; detail = ToString[r];'
    try:
        if kind == "solutions":
            listed = verin.to_wolfram(_finite_set(to_code([_finite_set(verin_result)])[0]))
            return (f"cs = N[ToExpression[{_quote(listed)}], 30]; cs = Flatten[{{#}}] & /@ cs; ms = N[vs /. r, 30]; "
                    "ok = Length[cs] == Length[ms] && AllTrue[ms, Function[s, "
                    "AnyTrue[cs, Norm[s - #] < 10^-20 &]]]; detail = ToString[{Length[ms], Length[cs]}];")
        parts = [verin.to_wolfram(p) for p in to_code(result_parts(verin_result))]
    except ValueError as error:
        return f'ok = Missing["untranslated"]; detail = {_quote(str(error))};'
    # Span checks consume a list of basis vectors, even when there is only
    # one. Old results may contain row or column matrices for those vectors.
    span = kind in ("null_space", "row_space", "column_space")
    c = parts[0] if len(parts) == 1 and not span else "{" + ", ".join(parts) + "}"
    load = f"verinWorkloadAnswer = ToExpression[{_quote(c)}]; "
    if kind == "matrix_polynomial":
        # Det and CharacteristicPolynomial may return a rational expression
        # whose denominator cancels. Compare to Verin's polynomial exactly.
        return load + ("ok = !ListQ[r] && !ListQ[verinWorkloadAnswer] && "
                       "Together[Expand[r - verinWorkloadAnswer]] === 0; "
                       'detail = If[ok, "same exact polynomial", "polynomials differ"];')
    if kind == "constant_identity":
        return load + ("ok = TrueQ[FullSimplify[r == verinWorkloadAnswer && r == f]]; "
                       'detail = If[ok, "both preserve the exact constant", "symbolic comparison did not finish"];')
    if kind == "antiderivative":
        return load + valid + ("cs = Flatten[{verinWorkloadAnswer}]; "
                               "ok = Length[fs] == Length[r] == Length[cs] && "
                               "AllTrue[Transpose[{fs, r}], valid @@ # &] && "
                               "AllTrue[Transpose[{fs, cs}], valid @@ # &]; "
                               "detail = ToString[{Length[fs], Length[r], Length[cs]}];")
    if kind == "antiderivative_single":
        return load + valid + ("ok = valid[f, First[r]] && valid[f, verinWorkloadAnswer]; "
                               "detail = ToString[{First[r], verinWorkloadAnswer}, InputForm];")
    if kind == "unit":
        return load + ("q = Together[r / verinWorkloadAnswer]; ok = r === verinWorkloadAnswer || MemberQ[{1, -1, I, -I}, q]; "
                       "detail = ToString[q, InputForm];")
    if kind == "factorization":
        return load + ("signature[e_] := Sort@DeleteCases[Replace[If[Head[e] === Times, List @@ e, {e}], "
                       "{Power[z_, k_Integer] :> {z, k}, z_ :> {z, 1}}, {1}], {_?NumericQ, _}]; "
                       "ok = Together[r - verinWorkloadAnswer] === 0 && signature[r] === signature[verinWorkloadAnswer]; "
                       "detail = If[ok, \"same factors\", \"factorizations differ\"];")
    if kind == "groebner":
        return load + ("verinWorkloadAnswer = Flatten[{verinWorkloadAnswer}]; nb[b_] := Sort[Expand[# / CoefficientRules[#, vs, ord][[1, 2]]] & /@ b]; "
                       "ok = nb[r] === nb[verinWorkloadAnswer]; detail = ToString[{Length[r], Length[verinWorkloadAnswer]}];")
    if kind == "null_space":
        return load + ("cv = Flatten /@ verinWorkloadAnswer; "
                       "ok = Length[cv] == Length[r] && MatrixRank[cv] == Length[r] && MatrixRank[Join[r, cv]] == Length[r]; "
                       "detail = ToString[{Length[r], Length[cv]}];")
    if kind in ("row_space", "column_space", "echelon_space"):
        group = "Transpose[m]" if kind == "column_space" else "m"
        vector = "cv = Flatten /@ verinWorkloadAnswer; "
        if kind == "echelon_space":
            vector = ("cv = verinWorkloadAnswer; "
                      "echelon[z_] := Module[{pivots}, pivots = (SelectFirst[Range[Length[#]], "
                      "Function[j, !PossibleZeroQ[#[[j]]]], Infinity] & /@ z); "
                      "OrderedQ[pivots] && DuplicateFreeQ[DeleteCases[pivots, Infinity]]]; ")
            test = "Dimensions[r] === Dimensions[m] && Dimensions[cv] === Dimensions[m] && echelon[r] && echelon[cv]"
        else:
            test = "Length[r] == rank && Length[cv] == rank"
        return (load + vector + f"Module[{{original = {group}, rank}}, rank = MatrixRank[original]; "
                f"ok = {test} && MatrixRank[r] == rank && MatrixRank[cv] == rank "
                "&& MatrixRank[Join[r, cv, original]] == rank]; "
                'detail = If[ok, "same subspace", "form or subspace differs"];')
    if kind == "rank":
        return load + "ok = r === verinWorkloadAnswer; detail = ToString[{r, verinWorkloadAnswer}];"
    return load + ("ok = r === verinWorkloadAnswer || Quiet@Check[Dimensions[r] === Dimensions[verinWorkloadAnswer] && AllTrue[Flatten[{Together[ExpandAll[r - verinWorkloadAnswer]]}], PossibleZeroQ], False]; "
                   "detail = If[ok, \"equal\", StringTake[ToString[r, InputForm], UpTo[200]]];")


def wolfram_batch(items: list[tuple[str, dict, str | None]], repeats: int) -> str:
    lines = []
    for key, translation, verin_result in items:
        lines.append(
            f"Block[{{fs, f, g, m, o4, b, ps, as, vs, ord, eqs, p, e, r, ok, detail, samples, deg, lc, prem, echelon, lift, same, qq, uu, ls, ms, rules, gaitCoordinates}}, "
            f"{translation['setup']} "
            f"{{samples, r}} = verinMeasure[{translation['body']}, {repeats}, 1, 60, 30]; "
            f"If[r === $Aborted, ok = Missing[\"timeout\"]; detail = \"\", "
            f"TimeConstrained[Block[{{verinWorkloadAnswer, q, cs, cv}}, {check_code(translation['check'], verin_result)}], "
            "60, (ok = False; detail = \"check timeout\")]]; "
            f"verinEmit[<|\"key\" -> {_quote(key)}, \"samples\" -> samples, "
            f"\"ok\" -> If[MissingQ[ok], ToString[ok], TrueQ[ok]], \"detail\" -> StringTake[ToString[detail], UpTo[300]]|>]];"
        )
    return "\n".join(lines)


def run(options) -> dict:
    """Measures every translated workload; returns rows keyed by id."""
    workloads = [w for w in definitions() if not options.only or any(o in w["id"] for o in options.only)]
    by_function: dict[str, list[dict]] = {}
    for w in workloads:
        by_function.setdefault(w["program"]["function"], []).append(w)
    translated = {f: translate(f) for f in by_function}
    representatives = {f: ws[0]["id"] for f, ws in by_function.items() if translated[f]}
    verin_rounds, wolfram_rounds = [], []
    if not representatives:
        return {w["id"]: {"function": f, "untranslated": why_untranslated(f)}
                for f, ws in by_function.items() for w in ws}
    threshold = None if options.no_wait else options.load
    with kernel.Session() as session:
        for _ in range(options.rounds):
            verin_numbers, numbers = {}, {}
            for function, representative in representatives.items():
                print(f"  mathematica: {function}", flush=True)
                with kernel.measurement(threshold):
                    values = run_verin([representative], options.repeats)
                    verin_numbers.update(values)
                    result = values.get(representative, {}).get("result")
                    script = wolfram_batch([(function, translated[function], result)], options.repeats)
                    for row in session.run(script, timeout=3600):
                        if "key" in row:
                            numbers[row["key"]] = row
                        else:
                            print("   kernel:", str(row)[:300], flush=True)
            verin_rounds.append(verin_numbers)
            wolfram_rounds.append(numbers)
    rows = {}
    for function, ws in by_function.items():
        for w in ws:
            row = {"function": function}
            if not translated[function]:
                row["untranslated"] = why_untranslated(function)
            else:
                representative = representatives[function]
                verin_values = [r.get(representative, {}) for r in verin_rounds]
                wolfram_values = [r.get(function, {}) for r in wolfram_rounds]
                samples = [s for v in wolfram_values for s in v.get("samples", []) if not s["aborted"]]
                row["notes"] = translated[function]["notes"]
                row["verin"] = _summary([s for v in verin_values for s in v.get("samples", [])])
                row["mathematica"] = _summary(samples)
                failures = [v for v in wolfram_values if v.get("ok") is not True or not v.get("samples")
                            or any(s["aborted"] for s in v["samples"])]
                row["check"] = not failures
                check_result = failures[0] if failures else wolfram_values[-1]
                row["check_detail"] = check_result.get("detail") or str(check_result.get("ok", "kernel did not report"))
                if not all(len(v.get("samples", [])) == options.repeats and not v.get("error")
                           and all(s["instructions"] is not None for s in v["samples"]) for v in verin_values):
                    row["check"] = False
                    row["verin_error"] = next((v["error"] for v in verin_values if v.get("error")), "no counters")
            rows[w["id"]] = row
    return rows


def _summary(samples: list[dict]) -> dict:
    def median(key):
        values = sorted(s[key] for s in samples if s.get(key) is not None)
        return statistics.median(values) if values else None
    counts = [s["instructions"] for s in samples if s.get("instructions")]
    middle = median("instructions")
    spread = (max(counts) - min(counts)) / middle if len(counts) > 1 and middle else None
    seconds = [s["seconds"] for s in samples if s.get("seconds") is not None]
    return {"instructions": middle, "seconds": median("seconds"), "samples": len(samples), "spread": spread,
            "wall_range": [min(seconds), max(seconds)] if len(seconds) > 1 else None}
