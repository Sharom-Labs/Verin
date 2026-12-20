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
        env=dict(kernel.bench_environment(), VERIN_CACHE="off", VERIN_BENCH_THREADS="1"),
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
    text = text.translate(str.maketrans("·−ℯⅈ", "*-EI"))
    text = text.replace("∞", "oo").replace("≠", "!=").replace("∧", "&").replace("∨", "|")
    text = re.sub(r"(?<![!<>=])=(?!=)", "==", text)
    text = text.translate(str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789"))
    powers = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹⁻", "0123456789-")
    text = re.sub(r"[⁻⁰¹²³⁴⁵⁶⁷⁸⁹]+", lambda m: "^(" + m[0].translate(powers) + ")", text)
    return verin.to_wolfram(text)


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
    return _pretty_wolfram(text[separators[1]+1:-1].replace("ImageSet(", "verinImageSet("))


def _conditional_solutions(verin_result: str) -> str:
    answer = _solution_set(verin_result)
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
            "ok = FreeQ[got, lower | $Failed] && TrueQ[Reduce[Xor[r, got], Join[vs, ps], as] === False]; "
            'detail = If[ok, "same solution condition, including exceptional parameters", "solution conditions not equivalent"]];')


def check_code(kind: str, verin_result: str | None) -> str:
    valid = ("valid[f_, g_] := FreeQ[g, Integrate] && AllTrue[{7/3, 29/7}, "
             "verinNumericZero[(D[g, x] - f) /. {a -> 3/7, b -> 5/11, x -> #}] &];")
    if kind == "definite_rate_cases":
        if verin_result not in ("complete in both rate cases", "complete in all rate cases"):
            return 'ok = False; detail = "Verin did not verify every rate case";'
        return ('ok = FreeQ[r, Integrate] && And @@ MapThread[TrueQ[FullSimplify[(r /. #1) - #2] === 0] &, {ps, e}]; '
                'detail = If[ok, "same exact rate specializations", "rate specialization differs"];')
    if kind == "checked_primitives":
        if verin_result == "complete, checked derivative":
            count = 1
        elif match := re.fullmatch(r"(\d+) complete, exact derivative", verin_result or ""):
            count = int(match[1])
        else:
            return 'ok = False; detail = "no independently verified Verin primitive";'
        return (f"ok = Length[fs] == Length[r] == {count} && "
                "And @@ MapThread[Function[{input, primitive}, FreeQ[primitive, Integrate] && "
                "With[{d0 = Refine[D[primitive, x] - input, as]}, "
                "AllTrue[ps, verinNumericZero[d0 /. {a -> 3/7, b -> 5/11, c -> 7/13, "
                "d -> 11/17, e -> 13/19, x -> #}] &]]], {fs, r}]; "
                "detail = If[ok, \"both checked against the shared derivative\", \"derivative check did not pass\"];")
    if verin_result is None:
        return 'ok = Missing["no Verin result"]; detail = "";'
    if kind in ("conditional_solutions", "series_value", "limit_values"):
        try:
            if kind == "conditional_solutions":
                return _conditional_solutions(verin_result)
            if kind == "series_value":
                order = re.search(r"(?: \+ )?O\((.+)\)$", verin_result)
                if not order:
                    raise ValueError("Verin did not report the series order")
                polynomial = _pretty_wolfram(verin_result[:order.start()] or "0")
                exponent = _pretty_wolfram(order[1]).replace("a^", "") if order[1] != "a" else "1"
                if not re.fullmatch(r"[0-9/()]+", exponent):
                    raise ValueError("invalid Verin series order")
                return (f"cs = ToExpression[{_quote(polynomial)}]; "
                        f"ok = Head[r] === SeriesData && TrueQ[r[[5]]/r[[6]] == {exponent}] "
                        "&& TrueQ[FullSimplify[Expand[Normal[r] - cs]] === 0]; "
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
    c = parts[0] if len(parts) == 1 else "{" + ", ".join(parts) + "}"
    load = f"verinWorkloadAnswer = ToExpression[{_quote(c)}]; "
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
        return load + ("cv = Flatten /@ If[Length[Dimensions[verinWorkloadAnswer]] == 2, {verinWorkloadAnswer}, verinWorkloadAnswer]; "
                       "ok = Length[cv] == Length[r] && MatrixRank[cv] == Length[r] && MatrixRank[Join[r, cv]] == Length[r]; "
                       "detail = ToString[{Length[r], Length[cv]}];")
    if kind == "rank":
        return load + "ok = r === verinWorkloadAnswer; detail = ToString[{r, verinWorkloadAnswer}];"
    return load + ("ok = r === verinWorkloadAnswer || Quiet@Check[AllTrue[Flatten[{Together[ExpandAll[r - verinWorkloadAnswer]]}], PossibleZeroQ], False]; "
                   "detail = If[ok, \"equal\", StringTake[ToString[r, InputForm], UpTo[200]]];")


def wolfram_batch(items: list[tuple[str, dict, str | None]], repeats: int) -> str:
    lines = []
    for key, translation, verin_result in items:
        lines.append(
            f"Block[{{fs, f, g, m, o4, b, ps, as, vs, ord, eqs, p, e, r, ok, detail, samples}}, "
            f"{translation['setup']} "
            f"{{samples, r}} = verinMeasure[{translation['body']}, {repeats}, 1, 60, 30]; "
            f"If[r === $Aborted, ok = Missing[\"timeout\"]; detail = \"\", "
            f"TimeConstrained[Block[{{verinWorkloadAnswer, q, cs, ms, cv}}, {check_code(translation['check'], verin_result)}], "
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
    with kernel.Session() as session:
        for _ in range(options.rounds):
            kernel.wait_until_quiet(None if options.no_wait else options.load)
            verin_numbers = run_verin(list(representatives.values()), options.repeats)
            verin_rounds.append(verin_numbers)
            modules: dict[str, list] = {}
            for function, representative in representatives.items():
                result = verin_numbers.get(representative, {}).get("result")
                modules.setdefault(function.split("::")[0], []).append((function, translated[function], result))
            numbers = {}
            for module, items in modules.items():
                print(f"  mathematica: {module} ({len(items)} programs)", flush=True)
                for row in session.run(wolfram_batch(items, options.repeats), timeout=3600):
                    if "key" in row:
                        numbers[row["key"]] = row
                    else:
                        print("   kernel:", str(row)[:300], flush=True)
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
                failures = [v for v in wolfram_values if v.get("ok") is not True
                            or any(s["aborted"] for s in v.get("samples", []))]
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
    return {"instructions": middle, "seconds": median("seconds"), "samples": len(samples), "spread": spread}
