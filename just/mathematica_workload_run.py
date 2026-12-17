"""The workload table of `just bench-mathematica workloads`: Cedar's
benchmark workloads that translate faithfully (`mathematica_workloads`),
measured on both sides and checked against each other.

Cedar runs in the harness's own child mode (`cedar-benchmarks child`,
release): the same measured region, floor, and warm-up as `just bench`.
Mathematica runs one kernel per program module; every item is set up,
warmed up once, then measured after `ClearSystemCache[]` each time.
Workloads sharing a program share one measurement.
"""

import json
import re
import subprocess
from pathlib import Path

import mathematica_cedar as cedar
import mathematica_kernel as kernel
from mathematica_checks import _finite_set, _quote
from mathematica_workloads import translate, why_untranslated

ROOT = Path(__file__).resolve().parent.parent
HARNESS = ROOT / "target" / "release" / "cedar-benchmarks"


def definitions() -> list[dict]:
    workloads = []
    for path in sorted((ROOT / "benchmarks" / "workloads").glob("*.json")):
        for workload in json.loads(path.read_text(encoding="utf-8"))["workloads"]:
            workload["file"] = path.name
            workloads.append(workload)
    return workloads


def run_cedar(ids: list[str], repeats: int) -> dict:
    """Per id: instructions and seconds (medians, floor subtracted), result."""
    completed = subprocess.run(
        kernel.low_priority([str(HARNESS), "child", str(repeats), *ids]),
        capture_output=True, text=True, check=False, env={"CEDAR_CACHE": "off", "PATH": "/usr/bin:/bin"},
    )
    lines = [json.loads(line) for line in completed.stdout.splitlines() if line.strip()]
    floor = lines[0]["floor"]
    floor_instructions = sorted(s["instructions"] for s in floor)[len(floor) // 2]
    results = {}
    for line in lines[1:]:
        samples = line.get("samples") or []
        instructions = sorted(max(0, s["instructions"] - floor_instructions) for s in samples)
        walls = sorted(s["wall_nanoseconds"] / 1e9 for s in samples)
        results[line["id"]] = {
            "instructions": instructions[len(instructions) // 2] if instructions else None,
            "seconds": walls[len(walls) // 2] if walls else None,
            "result": line.get("result"),
            "error": line.get("error"),
        }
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
    reply = cedar.run({"operation": "code", "expressions": parts, "repeats": 1, "warm_up": False}, 120)
    if reply.get("error"):
        raise ValueError(str(reply["error"])[:200])
    return [p for p in result_parts(reply["result"])]


def check_code(kind: str, cedar_result: str | None) -> str:
    valid = ("valid[f_, g_] := FreeQ[g, Integrate] && AllTrue[{7/3, 29/7}, "
             "cedarNumericZero[(D[g, x] - f) /. {a -> 3/7, b -> 5/11, x -> #}] &];")
    if kind == "antiderivative":
        return valid + " ok = AllTrue[Transpose[{fs, r}], valid @@ # &]; detail = ToString[Length[r]];"
    if kind == "antiderivative_single":
        return valid + " ok = valid[f, First[r]]; detail = ToString[First[r], InputForm];"
    if cedar_result is None:
        return 'ok = Missing["no Cedar result"]; detail = "";'
    try:
        parts = [cedar.to_wolfram(p) for p in to_code(result_parts(cedar_result))]
        if kind == "solutions":
            listed = cedar.to_wolfram(_finite_set(to_code([cedar_result])[0]))
            return (f"cs = N[ToExpression[{_quote(listed)}], 30]; ms = N[vs /. r, 30]; "
                    "ok = Length[cs] == Length[ms] && AllTrue[ms, Function[s, "
                    "AnyTrue[cs, Norm[s - #] < 10^-20 &]]]; detail = ToString[{Length[ms], Length[cs]}];")
    except ValueError as error:
        return f'ok = Missing["untranslated"]; detail = {_quote(str(error))};'
    c = parts[0] if len(parts) == 1 else "{" + ", ".join(parts) + "}"
    load = f"c = ToExpression[{_quote(c)}]; "
    if kind == "unit":
        return load + ("q = Together[r / c]; ok = MemberQ[{1, -1, I, -I}, q]; "
                       "detail = ToString[q, InputForm];")
    if kind == "groebner":
        return load + ("c = Flatten[{c}]; nb[b_] := Sort[Expand[# / CoefficientRules[#, vs, ord][[1, 2]]] & /@ b]; "
                       "ok = nb[r] === nb[c]; detail = ToString[{Length[r], Length[c]}];")
    if kind == "null_space":
        return load + ("cv = Flatten /@ If[Length[Dimensions[c]] == 2, {c}, c]; "
                       "ok = Length[cv] == Length[r] && MatrixRank[Join[r, cv]] == Length[r]; "
                       "detail = ToString[{Length[r], Length[cv]}];")
    if kind == "rank":
        return load + "ok = r === c; detail = ToString[{r, c}];"
    return load + ("ok = Quiet@Check[AllTrue[Flatten[{Together[ExpandAll[r - c]]}], PossibleZeroQ], False]; "
                   "detail = If[ok, \"equal\", StringTake[ToString[r, InputForm], UpTo[200]]];")


def wolfram_batch(items: list[tuple[str, dict, str | None]], repeats: int) -> str:
    lines = []
    for key, translation, cedar_result in items:
        lines.append(
            f"Block[{{fs, f, m, o4, b, ps, vs, ord, eqs, p, e, r, c, ok, detail, samples}}, "
            f"{translation['setup']} "
            f"{{samples, r}} = cedarMeasure[{translation['body']}, {repeats}, 1, 60, 30]; "
            f"If[r === $Aborted, ok = Missing[\"timeout\"]; detail = \"\", "
            f"{check_code(translation['check'], cedar_result)}]; "
            f"cedarEmit[<|\"key\" -> {_quote(key)}, \"samples\" -> samples, "
            f"\"ok\" -> If[MissingQ[ok], ToString[ok], ok], \"detail\" -> StringTake[ToString[detail], UpTo[300]]|>]];"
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
    cedar_rounds, wolfram_rounds = [], []
    session = kernel.Session()
    for _ in range(options.rounds):
        if not options.no_wait:
            kernel.wait_until_quiet(options.load)
        cedar_numbers = run_cedar(list(representatives.values()), options.repeats)
        cedar_rounds.append(cedar_numbers)
        modules: dict[str, list] = {}
        for function, representative in representatives.items():
            result = cedar_numbers.get(representative, {}).get("result")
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
    session.close()
    rows = {}
    for function, ws in by_function.items():
        for w in ws:
            row = {"function": function}
            if not translated[function]:
                row["untranslated"] = why_untranslated(function)
            else:
                representative = representatives[function]
                cedar_values = [r.get(representative, {}) for r in cedar_rounds]
                wolfram_values = [r.get(function, {}) for r in wolfram_rounds]
                samples = [s for v in wolfram_values for s in v.get("samples", [])]
                row["notes"] = translated[function]["notes"]
                row["cedar"] = _summary([{"instructions": v.get("instructions"), "seconds": v.get("seconds")} for v in cedar_values])
                row["mathematica"] = _summary(samples)
                row["check"] = wolfram_values[-1].get("ok") if wolfram_values else None
                row["check_detail"] = wolfram_values[-1].get("detail") if wolfram_values else None
            rows[w["id"]] = row
    return rows


def _summary(samples: list[dict]) -> dict:
    def median(key):
        values = sorted(s[key] for s in samples if s.get(key) is not None)
        return values[len(values) // 2] if values else None
    counts = [s["instructions"] for s in samples if s.get("instructions")]
    middle = median("instructions")
    spread = (max(counts) - min(counts)) / middle if len(counts) > 1 and middle else None
    return {"instructions": middle, "seconds": median("seconds"), "samples": len(samples), "spread": spread}
