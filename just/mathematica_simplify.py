# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Paired real-source simplify comparisons, without importing SymPy."""

import argparse
import hashlib
import json
import platform
import re
import statistics
import subprocess
from pathlib import Path

import mathematica_kernel as kernel
import mathematica_verin as verin
from machine_lock import machine_lock
from mathematica_simplify_ladders import FAMILIES, ladder_cases

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = ROOT / "benchmarks/mathematica/simplify.json"
PAIRS = {"passes": "Simplify", "search": "FullSimplify"}
# These check values on the source domain, not equality of domains. A proof
# attempt that cannot resolve equality is inconclusive, not a regression.
CHECK = r"""
Clear[comparisonEqual, comparisonFinite, comparisonWitness];
verinVersine[x_] := 2 Haversine[x];
comparisonEqual[a_, b_] := TrueQ[a === b] ||
    TrueQ[Quiet[FullSimplify[a == b, TimeConstraint -> 1]]] ||
    (NumericQ[a] && NumericQ[b] && FreeQ[{a, b}, _Real] &&
      TrueQ[TimeConstrained[Quiet[RootReduce[a - b]] === 0, 1, False]]);
(* Inspect the held tree after substitution: evaluation can hide a missing
   binding by cancelling the term in which that symbol occurs. *)
comparisonUnbound[held_] := Union@Cases[held,
    s_Symbol /; Context[Unevaluated[s]] === "Global`" &&
        !MemberQ[{verinVersine, verinRootOf, Undefined}, Unevaluated[s]] :> SymbolName[Unevaluated[s]],
    {0, Infinity}, Heads -> True];
comparisonUndefined[v_] := !FreeQ[v, Indeterminate | _DirectedInfinity | Undefined];
comparisonFinite[v_] := !comparisonUndefined[v] && FreeQ[v, $Aborted] && NumericQ[v];
comparisonWitness[a_, b_] := Module[{diff = Quiet[N[a - b, 50]]},
    comparisonFinite[a] && comparisonFinite[b] && comparisonFinite[diff] &&
    TrueQ[Abs[diff] > 10^-25 Max[1, Abs[N[a, 50]], Abs[N[b, 50]]]]];
"""
DEFAULT_PROBES = (
    {"x": "2/3", "y": "3/5", "z": "1/7", "t": "5/11", "a": "4/13", "b": "2/5"},
    {"x": "1/5+I/7", "y": "-2/3+I/11", "z": "3/8", "t": "1/9", "a": "4/7", "b": "1/3+I/5"},
    {"x": "-2/7", "y": "3/2", "z": "-1/3", "t": "1/8", "a": "-2/3", "b": "4/11"},
)


def wolfram_expression(text, *, held=False):
    wrapper = ", InputForm, HoldComplete" if held else ""
    return f"ToExpression[{json.dumps(text, ensure_ascii=False)}{wrapper}]"


def wl(text, *, held=False):
    return wolfram_expression(verin.to_wolfram(text), held=held)


RELATIONS = {"equal_to": "Equal", "not_equal_to": "Unequal", "less_than": "Less",
             "less_than_or_equal_to": "LessEqual", "greater_than": "Greater",
             "greater_than_or_equal_to": "GreaterEqual"}


def condition(text):
    if text.startswith("~"):
        return f"Not[{condition(text[1:])}]"
    match = re.fullmatch(r"(.+)\.([a-z_]+)\((.+)\)", text)
    if match and match[2] in RELATIONS:
        return f"{RELATIONS[match[2]]}[{verin.to_wolfram(match[1])}, {verin.to_wolfram(match[3])}]"
    if match and match[2] == "element_of" and match[3] in ("Integers", "Naturals"):
        value = verin.to_wolfram(match[1])
        integers = f"Element[{value}, Integers]"
        if match[3] == "Naturals":
            return f"And[{integers}, GreaterEqual[{value}, 0]]"
        return integers
    return verin.to_wolfram(text)


def held_conditions(conditions):
    return wolfram_expression("{" + ", ".join(map(condition, conditions)) + "}", held=True)


def probes(case):
    defaults = case.get("probe_defaults", {})
    points = [*(p | defaults for p in DEFAULT_PROBES),
              *(DEFAULT_PROBES[0] | defaults | p for p in case.get("probes", []))]
    # Instantiate opaque function heads for numeric probes only. The exact
    # reference comparison below still uses the uninterpreted functions.
    functions = {f: f"Function[{i + 1} + Slot[1]]" for i, f in enumerate(case.get("functions", []))}
    return "{" + ", ".join("{" + ", ".join(f"{k} -> ({v})" for k, v in (functions | p).items()) + "}"
                            for p in points) + "}"


def measure(kernel_session, case, strategy, budget_ms, repeats):
    budget = f"{budget_ms}/1000"
    options = f", TimeConstraint -> {budget}" if strategy == "search" else ""
    body = f"{PAIRS[strategy]}[source{options}]"
    # The outer limit is a safety watchdog, not FullSimplify's search budget.
    limit = max(10, 2 * budget_ms / 1000)
    return kernel_session.run(f"""
        source = {wl(case['expression'])};
        warm = verinOnce[{body}, {limit}][[3]];
        samples = {{}}; answers = {{}};
        If[warm === $Aborted, AppendTo[answers, "$Aborted"],
            Do[
                {{sample, answer}} = verinMeasure[{body}, 1, 0, {limit}, {limit}];
                samples = Join[samples, sample];
                AppendTo[answers, ToString[answer, InputForm]];
                If[answer === $Aborted, Break[]], {{ {repeats} }}]];
        verinEmit[<|"samples" -> samples, "result" -> First[answers],
            "stable" -> (SameQ @@ answers)|>];
    """, (repeats + 1) * limit + 15)[0]


class MissingProbeVariable(ValueError):
    """A symbolic input did not receive a numeric probe binding."""


def comparison_code(case, result, answer_held):
    """Assign comparisonAudit using identical held probes in both runners."""
    candidate = wl(result["value"], held=True)
    conditions = held_conditions(result["conditions"])
    source_conditions = held_conditions(case.get("source_conditions", []))
    # to_wolfram drops .assume; refuse to silently discard a nested guard.
    if any(".assume(" in text for text in [result["value"], *result["conditions"]]):
        raise ValueError("nested guard in result")
    return f"""
        (* Substituting into an already evaluated expression can erase a
           source pole, e.g. when Wolfram evaluates Cos[x] Tan[x] to Sin[x]. *)
        sourceHeld = {wl(case['expression'], held=True)};
        expectedHeld = {wl(case['reference'], held=True)};
        answerHeld = {answer_held};
        candidateHeld = {candidate}; guardHeld = {conditions}; sourceGuardHeld = {source_conditions};
        comparisonPoints = {probes(case)};
        heldInputs = {{sourceHeld, expectedHeld, answerHeld, candidateHeld, guardHeld, sourceGuardHeld}};
        missing = Map[comparisonUnbound[heldInputs /. #] &, comparisonPoints];
        comparisonAudit = If[AnyTrue[missing, # =!= {{}} &],
            <|"missing_probe_variables" -> missing|>,
        {{source, expected, answer, candidate, conditions}} = ReleaseHold /@
            {{sourceHeld, expectedHeld, answerHeld, candidateHeld, guardHeld}};
        comparisonResults = Map[Function[point, Module[{{a, b, c, guards}},
            (* Even with held substitution, evaluation can mask an undefined
               subexpression, e.g. by taking the reciprocal of ComplexInfinity. *)
            a = If[MemberQ[Quiet[ReleaseHold[sourceGuardHeld /. point]], False], Undefined,
                   Quiet[ReleaseHold[sourceHeld /. point]]]; b = Quiet[answer /. point];
            c = Quiet[ReleaseHold[candidateHeld /. point]];
            guards = Quiet[ReleaseHold[guardHeld /. point]];
            {{comparisonWitness[a, c] && AllTrue[guards, TrueQ],
              comparisonFinite[a] && (!comparisonFinite[c] || MemberQ[guards, False]),
              comparisonUndefined[a] && comparisonFinite[c] && AllTrue[guards, TrueQ],
              comparisonUndefined[a] && comparisonFinite[b],
              comparisonWitness[a, b] || (comparisonFinite[a] && !comparisonFinite[b]),
              comparisonFinite[a] && !AllTrue[guards, MatchQ[#, True | False] &]}}
        ]], comparisonPoints];
        values = TimeConstrained[{{comparisonEqual[source, expected],
            comparisonEqual[answer, expected], comparisonEqual[candidate, expected]}}, 8,
            {{False, False, False}}];
        <|"status" -> Which[!(And @@ values[[1 ;; 2]]), "unverified-reference",
           MemberQ[comparisonResults[[All, 5]], True], "mathematica-counterexample",
           MemberQ[comparisonResults[[All, 1]], True], "wrong-value",
           MemberQ[comparisonResults[[All, 2]], True], "lost-domain",
           MemberQ[comparisonResults[[All, 3]], True], "extended-domain",
           MemberQ[comparisonResults[[All, 6]], True], "unverified-guard",
           !Last[values], "unverified-value", True, "value-equal"],
          "checks" -> values, "probes" -> comparisonResults,
          "sizes" -> (LeafCount /@ {{source, answer, candidate}}),
          "guards" -> (ToString[#, InputForm] & /@ conditions)|>];
    """


def check(kernel_session, case, mathematica, rust):
    result = rust.get("simplify") or {}
    if not result.get("complete") or mathematica.get("result") == "$Aborted":
        return {"status": "incomplete", "detail": rust.get("error")}
    try:
        code = comparison_code(case, result, wolfram_expression(mathematica["result"], held=True))
    except (KeyError, ValueError) as exc:
        return {"status": "untranslated", "detail": str(exc)}
    audit = kernel_session.run(code + "verinEmit[comparisonAudit];", 15)[0]
    if "missing_probe_variables" in audit:
        details = "; ".join(f"probe {i}: {', '.join(names)}" for i, names in
                            enumerate(audit["missing_probe_variables"], start=1) if names)
        raise MissingProbeVariable(f"{case['id']}: missing probe bindings ({details})")
    return audit


def sweep_check_code(case, rust):
    """Use the measured result r, and don't admit unlike answers to scaling fits."""
    result = rust.get("simplify") or {}
    if not result.get("complete"):
        return 'ok = False; detail = "incomplete simplification";'
    try:
        code = comparison_code(case, result, "Function[value, HoldComplete[value]][r]")
    except (KeyError, ValueError):
        return 'ok = False; detail = "untranslated simplification";'
    return CHECK + code + r"""
        ok = False;
        detail = Lookup[comparisonAudit, "status", "missing probe binding"];
        If[detail === "value-equal",
            comparisonSizes = comparisonAudit["sizes"];
            If[MemberQ[comparisonAudit["probes"][[All, 4]], True],
                detail = "Mathematica fills a sampled hole",
                If[comparisonSizes[[3]] > comparisonSizes[[2]],
                    detail = "Verin returned a larger value",
                    ok = True]];
            detail = ToString[{detail, comparisonSizes}, InputForm]];
    """


def med_ms(numbers, scale):
    return scale * statistics.median(numbers) if numbers else None


def summary(row):
    rust = row["verin"]
    raw = row["mathematica"].get("samples", [])
    m_ms = med_ms([s["seconds"] for s in raw if not s["aborted"]], 1000)
    v_ms = med_ms(rust.get("wall_nanoseconds", []), 1e-6)
    status = row["check"].get("status", "error")
    sizes = row["check"].get("sizes")
    size_gap = sizes[2] - sizes[1] if sizes else 0
    domain_difference = any(p[3] for p in row["check"].get("probes", []))
    equal_value = status == "value-equal"
    delta = None if v_ms is None or m_ms is None else v_ms - m_ms
    return dict(id=row["id"], pairing=row["pairing"], status=status, sizes=sizes,
                mathematica_extended_domain=domain_difference, verin_ms=v_ms, mathematica_ms=m_ms,
                size_gap=size_gap if equal_value else None,
                delta_ms=delta,
                lost_ms=delta if equal_value and not domain_difference and size_gap <= 0 else None)


def rankings(rows):
    summaries = list(map(summary, rows))
    return dict(
        timing_rank={f"{strategy}/{name}": sorted(
            (s for s in summaries if s["pairing"] == f"{strategy}/{name}"),
            key=lambda s: (s["delta_ms"] is None, -(s["delta_ms"] or 0), s["id"]),
        ) for strategy, name in PAIRS.items()},
        correctness=[s for s in summaries if s["status"] in
                     ("verin-error", "lost-domain", "extended-domain", "wrong-value")],
        quality=sorted((s for s in summaries if (s["size_gap"] or 0) > 0), key=lambda s: -s["size_gap"]),
        clock=sorted((s for s in summaries if (s["lost_ms"] or 0) > 0), key=lambda s: -s["lost_ms"]),
    )


def report(metadata, rows):
    groups = rankings(rows)
    lines = ["# Simplification gaps", "",
             f"Verin `{metadata['commit'][:12]}` and {metadata['version']}.",
             f"Search budget: {metadata['full_simplify_budget_ms']} ms on each side.",
             f"Compared {len(rows)} of {metadata['expected_rows']} requested pairings.", ""]
    for title, group in (("Correctness", "correctness"), ("Answer size", "quality"), ("Clock", "clock")):
        lines += [f"## {title}", "", "| Workload | Pairing | Status | Verin | Mathematica | Gap |",
                  "|---|---|---|---:|---:|---:|"]
        if not groups[group]:
            lines += ["| — | — | No ranked rows | — | — | — |", ""]
            continue
        for row in groups[group]:
            sizes = row["sizes"]
            if group == "quality":
                gap, left, right = f"+{row['size_gap']} leaves", sizes[2], sizes[1]
            elif group == "clock":
                gap = f"+{row['lost_ms']:.4f} ms"
                left, right = f"{row['verin_ms']:.4f} ms", f"{row['mathematica_ms']:.4f} ms"
            else:
                gap = left = right = "—"
            status = row["status"]
            if row["mathematica_extended_domain"]:
                status += "; Mathematica fills a sampled hole"
            lines.append(f"| {row['id']} | {row['pairing']} | {status} | {left} | {right} | {gap} |")
        lines.append("")
    ladders = sorted((row for row in rows if "family" in row),
                     key=lambda row: (row["family"], row["size"], row["pairing"]))
    if ladders:
        lines += ["## Size ladders", "",
                  "Warmed wall-time medians, including unranked results.", "",
                  "| Family | Size | Pairing | Input leaves | Audit | Verin ms | Mathematica ms |",
                  "|---|---:|---|---:|---|---:|---:|"]
        for row in ladders:
            result = summary(row)
            leaves = result["sizes"][0] if result["sizes"] else "—"
            status = result["status"]
            if result["mathematica_extended_domain"]:
                status += "; Mathematica fills a sampled hole"
            v, m = (f"{result[k]:.4f}" if result[k] is not None else "—"
                    for k in ("verin_ms", "mathematica_ms"))
            lines.append(f"| {row['family']} | {row['size']} | {row['pairing']} | {leaves} | {status} | {v} | {m} |")
        lines.append("")
    if not ladders:
        lines += ["## Full wall-time rankings", "",
                  "Delta is Verin minus Mathematica (warmed median ms). A positive value is a loss,",
                  "but differing answer sizes, domains or unverified results are not equal-result comparisons.", ""]
        for pairing, ordered in groups["timing_rank"].items():
            if not ordered:
                continue
            lines += [f"### {pairing}", "",
                      "| Rank | Workload | Verin ms | Mathematica ms | Delta ms | Audit |",
                      "|---:|---|---:|---:|---:|---|"]
            for place, row in enumerate(ordered, start=1):
                status = row["status"]
                if row["mathematica_extended_domain"]:
                    status += "; Mathematica fills a sampled hole"
                if row["size_gap"]:
                    status += f"; Verin {row['size_gap']:+d} leaves"
                v, m, d = (f"{row[k]:+.4f}" if k == "delta_ms" and row[k] is not None else
                           f"{row[k]:.4f}" if row[k] is not None else "—"
                           for k in ("verin_ms", "mathematica_ms", "delta_ms"))
                lines.append(f"| {place if row['delta_ms'] is not None else '—'} | {row['id']} | {v} | {m} | {d} | {status} |")
            lines.append("")
    ranked_statuses = {s["status"] for s in groups["correctness"]} | {"value-equal"}
    other = [row for row in map(summary, rows) if row["status"] not in ranked_statuses]
    if other:
        lines += ["## Unranked verification outcomes", ""]
        lines.extend(f"- {row['id']} ({row['pairing']}): {row['status']}" for row in other)
    return "\n".join(lines) + "\n"


def save(path, metadata, row):
    # Commit only this pairing. Another run may have written while it was timed.
    with machine_lock("mathematica-store"):
        prior = json.loads(path.read_text(encoding="utf-8")) if path.exists() else {}
        settings = {k: v for k, v in metadata.items() if k != "requested_rows"}
        if prior and any(prior.get(k) != v for k, v in settings.items()):
            raise ValueError(f"different comparison settings in {path}; choose another --output")
        merged = {(old["id"], old["pairing"]): old for old in prior.get("rows", [])}
        wanted = (set(metadata["requested_rows"]) | set(merged)
                  | {tuple(pair) for pair in prior.get("requested_rows", [])})
        merged[row["id"], row["pairing"]] = row
        rows = list(merged.values())
        record = dict(settings, requested_rows=sorted(wanted),
                      expected_rows=max(len(wanted), prior.get("expected_rows", 0)))
        path.parent.mkdir(parents=True, exist_ok=True)
        for dest, content in ((path, json.dumps(dict(record, rows=rows, **rankings(rows)), indent=2) + "\n"),
                              (path.with_suffix(".md"), report(record, rows))):
            tmp = dest.with_suffix(dest.suffix + ".tmp")
            tmp.write_text(content, encoding="utf-8")
            tmp.replace(dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--sweep", type=Path, help="previously built sweep executable")
    parser.add_argument("--revision", help="source revision of a previously built --sweep")
    parser.add_argument("--only", action="append", default=[], help="select case IDs by substring")
    parser.add_argument("--ladder", action="append", choices=FAMILIES, default=[],
                        help="generate a size ladder instead of using the fixed corpus; repeatable")
    parser.add_argument("--strategy", action="append", choices=PAIRS, default=[],
                        help="select passes or search; the default compares both")
    parser.add_argument("--size", action="append", type=int, default=[],
                        help="generator width per ladder rung; repeatable")
    parser.add_argument("--budget-ms", type=int, help="override the search budget on both engines")
    parser.add_argument("--load", type=float, default=8)
    parser.add_argument("--repeats", type=int, default=9)
    parser.add_argument("--rounds", type=int, default=3)
    args = parser.parse_args()
    if args.output.suffix != ".json":
        parser.error("--output must name a .json file; a Markdown report is written alongside it")
    if bool(args.sweep) != bool(args.revision):
        parser.error("--sweep and --revision must be supplied together")
    executable = (args.sweep or verin.EXECUTABLE).resolve()
    revision = subprocess.check_output(
        ["git", "rev-parse", args.revision or "HEAD"], cwd=ROOT, text=True,
    ).strip()
    if not executable.is_file():
        parser.error(f"no sweep executable at {executable}; build it in release mode first")
    if args.rounds <= 0 or args.repeats <= 0:
        parser.error("--rounds and --repeats must be positive")
    fixture_bytes = FIXTURE.read_bytes()
    fixture = json.loads(fixture_bytes)
    if (args.size and not args.ladder) or any(s < 1 for s in args.size):
        parser.error("--size requires --ladder and must be positive")
    generated = list(ladder_cases(args.ladder, args.size)) if args.ladder else fixture["cases"]
    cases = [c for c in generated if not args.only or any(s in c["id"] for s in args.only)]
    if not cases:
        parser.error("no matching cases")
    budget = fixture["full_simplify_budget_ms"] if args.budget_ms is None else args.budget_ms
    if budget <= 0:
        parser.error("the search budget must be positive")
    if args.ladder:
        # The generated source, references and probe points are the fixture
        # contract, including when the same revision is benchmarked later.
        fixture_bytes = json.dumps(generated, sort_keys=True).encode()
    pairs = {strategy: function for strategy, function in PAIRS.items()
             if not args.strategy or strategy in args.strategy}
    with kernel.Session() as session:
        with kernel.measurement(args.load):
            info = session.run(CHECK + 'verinEmit[<|"version" -> $Version|>];', 30)[0]
        metadata = dict(version=info["version"], machine=platform.machine(),
                        repetitions=args.repeats, paired_rounds=args.rounds, load_limit=args.load,
                        commit=revision, full_simplify_budget_ms=budget,
                        sympy_revision=fixture["sympy_revision"],
                        fixture_sha256=hashlib.sha256(fixture_bytes).hexdigest(),
                        requested_rows=[(case["id"], f"{strategy}/{function}") for case in cases
                                        for strategy, function in pairs.items()])
        for i, case in enumerate(cases):
            for j, (strategy, function) in enumerate(pairs.items()):
                request = dict(operation="simplify", expressions=[case["expression"]],
                               strategy=strategy, repeats=args.repeats,
                               functions=case.get("functions", []))
                if strategy == "search":
                    request["budget_ms"] = budget
                rust_runs, math_runs = [], []
                for r in range(args.rounds):
                    with kernel.measurement(args.load):
                        funcs = (lambda: rust_runs.append(verin.run(request, max(60, (args.repeats + 1) * (budget / 1000 + 2)), executable)),
                                 lambda: math_runs.append(measure(session, case, strategy, budget, args.repeats)))
                        for f in funcs[::(-1 if (i + j + r) % 2 else 1)]:
                            f()
                results = {(m.get("result"), v.get("result"), json.dumps(v.get("simplify")))
                           for m, v in zip(math_runs, rust_runs)}
                if any(m.get("error") for m in math_runs):
                    audit = {"status": "mathematica-error"}
                elif any(v.get("error") for v in rust_runs):
                    audit = {"status": "verin-error"}
                elif (len(results) != 1 or any(not m["stable"] for m in math_runs)
                      or any(not v.get("simplify_stable", True) for v in rust_runs)):
                    audit = {"status": "unstable"}
                else:
                    try:
                        with kernel.measurement(args.load):
                            audit = check(session, case, math_runs[0], rust_runs[0])
                    except MissingProbeVariable as error:
                        parser.error(str(error))
                row = dict(id=case["id"], pairing=f"{strategy}/{function}", check=audit,
                           verin=rust_runs[0] | {"wall_nanoseconds": [s for v in rust_runs for s in v.get("wall_nanoseconds", [])]},
                           mathematica=math_runs[0] | {"samples": [s for m in math_runs for s in m.get("samples", [])]},
                           rounds=[dict(verin=v, mathematica=m) for v, m in zip(rust_runs, math_runs)])
                if "family" in case:
                    row.update(family=case["family"], size=case["size"])
                print(summary(row), flush=True)
                try:
                    save(args.output, metadata, row)
                except ValueError as error:
                    parser.error(str(error))


if __name__ == "__main__":
    main()
