"""Measure registered real-source Simplify and FullSimplify challenges."""

import hashlib
import json
import platform
import statistics
import time
from pathlib import Path

import mathematica_kernel as kernel
import mathematica_verin as verin
from machine_lock import machine_lock
from mathematica_scaling_run import Budget, PASS_LIMIT
from mathematica_simplify import CHECK, held_conditions, wolfram_expression
from sympy_simplify_replay import AUDIT, MODES, Scalar, native_result

FIXTURE = Path(__file__).resolve().parents[1] / 'benchmarks/mathematica/real-simplify.json'
BUDGET_MS = 9800
# Each predicate describes the same domain as the declaration in the native
# request, not all the properties of the original captured SymPy symbol.
DOMAINS = {
    'Complexes': ('Element[{x}, Complexes]', {'complex': True}),
    'Reals': ('Element[{x}, Reals]', {'real': True}),
    'ExtendedReals': ('(Element[{x}, Reals] || {x} == Infinity || {x} == -Infinity)', {'real': True}),
    'Rationals': ('Element[{x}, Rationals]', {'real': True, 'rational': True}),
    'Integers': ('Element[{x}, Integers]', {'real': True, 'integer': True}),
    'Naturals': ('(Element[{x}, Integers] && {x} >= 0)', {'real': True, 'integer': True, 'nonnegative': True}),
    **{f'{sign.capitalize()}Reals': (f'(Element[{{x}}, Reals] && {{x}} {op} 0)', {'real': True, sign: True})
       for sign, op in [('positive', '>'), ('negative', '<'), ('nonnegative', '>='), ('nonpositive', '<=')]},
}


def assumptions(case):
    return 'And[' + ','.join(DOMAINS[d][0].format(x=x) for x, d in case['domains'].items()) + ']'


def probe_rules(case):
    form = Scalar()
    form.symbols = {x: (x, DOMAINS[d][1]) for x, d in case['domains'].items()}
    form.functions = {f: f for f in case['functions']}
    return form.probe_rules()


def native_request(case, repeats):
    return dict(operation='simplify', expressions=[case['expression']], strategy=case['strategy'],
                budget_ms=BUDGET_MS, symbol_domains=case['domains'], functions=case['functions'], repeats=repeats)


def wolfram_measure(session, case, repeats, deadline):
    extra = f', TimeConstraint -> {BUDGET_MS}/1000' if case['strategy'] == 'search' else ''
    body = f'{MODES[case["strategy"]]}[workloadInput, Assumptions -> workloadDomain{extra}]'
    return session.run(f'''
        workloadInput = {wolfram_expression(case['wolfram'])};
        workloadDomain = {assumptions(case)};
        workloadWarm = verinOnce[{body}, 12][[3]];
        workloadSamples = {{}}; workloadAnswers = {{}};
        If[workloadWarm === $Aborted, AppendTo[workloadAnswers, "$Aborted"],
            Do[{{oneSample, oneAnswer}} = verinMeasure[{body}, 1, 0, 12, 12];
                workloadSamples = Join[workloadSamples, oneSample];
                AppendTo[workloadAnswers, ToString[oneAnswer, InputForm]];
                If[oneAnswer === $Aborted, Break[]], {{{repeats}}}]];
        verinEmit[<|"samples" -> workloadSamples, "result" -> First[workloadAnswers],
            "stable" -> (SameQ @@ workloadAnswers), "version" -> $Version|>];
    ''', (repeats + 1) * 12 + 3, deadline=deadline)[0]


# Syntactic sufficient condition for totality on finite scalar inputs, not
# analyticity: a principal positive rational power is defined even on its
# branch cut and at zero. Other open cases still need separate evidence.
ENTIRE = r'''
workloadEntire[HoldComplete[_Integer | _Rational | _Symbol]] := True;
workloadEntire[HoldComplete[Rational[_Integer, n_Integer]]] := n != 0;
workloadEntire[HoldComplete[Times[_Integer, Power[n_Integer, -1]]]] := n != 0;
workloadPositive[h_] := TrueQ[TimeConstrained[Quiet[Refine[ReleaseHold[h] > 0, workloadDomain]], .1, False]];
workloadNonzero[h_] := TrueQ[TimeConstrained[Quiet[Refine[ReleaseHold[h] != 0, workloadDomain]], .1, False]];
workloadEntire[HoldComplete[Power[base_, n_Integer]]] := workloadEntire[HoldComplete[base]] &&
    (n > 0 || workloadNonzero[HoldComplete[base]]);
workloadEntire[HoldComplete[Log[base_]]] := workloadEntire[HoldComplete[base]] && workloadPositive[HoldComplete[base]];
workloadEntire[HoldComplete[Power[base_, p_Rational]]] := workloadEntire[HoldComplete[base]] &&
    (p > 0 || workloadPositive[HoldComplete[base]]);
workloadEntire[HoldComplete[Power[E, exponent_]]] := workloadEntire[HoldComplete[exponent]];
workloadEntire[h : HoldComplete[(Plus | Times | Sin | Cos | Sinh | Cosh | Exp | Abs | Sqrt | Identity)[args___]]] :=
    AllTrue[Table[Extract[h, {1, i}, HoldComplete], {i, Length[HoldComplete[args]]}], workloadEntire];
workloadEntire[_] := False;
(* This fallback compares two principal roots through their radicands.
   Abs[t] can be read as a principal root only when t is real. No numeric
   approximation or unproved sign test can certify value equality. *)
workloadRoot[HoldComplete[Sqrt[t_]]] := {t};
workloadRoot[HoldComplete[Power[t_, p_]]] /; TrueQ[p === 1/2] := {t};
workloadRoot[HoldComplete[Abs[t_]]] := If[Im[t] === 0 || TrueQ[Refine[Element[t, Reals]]], {t^2}, {}];
workloadRoot[_] := {};
workloadEqualRoots[a_, b_] := TimeConstrained[Quiet[Module[{r = workloadRoot[a], s = workloadRoot[b], d},
    If[r === {} || s === {}, Return[False]];
    d = Expand[First[r] - First[s]];
    If[d === 0, Return[True]];
    d = Expand[TrigToExp[d]];
    d === 0 || TrueQ[FullSimplify[d == 0, TimeConstraint -> .3]]]], .8, False];
workloadClosedAudit[old_, source_, answer_] := If[old["status"] === "unverified" &&
    suiteDefined[source] && suiteDefined[answer] &&
    With[{a = ReleaseHold[source], b = ReleaseHold[answer]},
        suiteFinite[a] && suiteFinite[b] && workloadEqualRoots[source, answer]],
    Join[old, <|"status" -> "value-equal"|>], old];
(* Axis probes replace exactly one binding, keeping function rules intact.
   The unit baseline supplies simple exact products such as 1 * Pi. *)
workloadAxisPoints[points_, vars_] := If[Length[points] == 0 || Length[vars] == 0, {},
    With[{base = Last[points], unit = Join[Select[Last[points], !MemberQ[vars, First[#]] &],
        (# -> 1 & /@ vars)]}, Flatten[Table[Join[Select[p, First[#] =!= x &], {x -> z}],
        {p, {base, unit}}, {x, Take[vars, UpTo[4]]}, {z, {0, Pi/2, Pi, I}}], 2]]];
(* Search a small, bounded single-variable real slice for exact poles. A
   returned rule is just another probe, never a proof of domain equality. *)
workloadPolePoints[h_, vars_, set_] := Module[{bases, x, roots},
    If[Length[vars] != 1, Return[{}]];
    x = First[vars];
    bases = DeleteDuplicates[Join[
        Cases[h, Power[b_, n : (_Integer | _Rational)?Negative] :> HoldComplete[b], {0, Infinity}],
        Cases[h, (Tan | Sec)[t_] :> HoldComplete[Cos[t]], {0, Infinity}],
        Cases[h, (Cot | Csc)[t_] :> HoldComplete[Sin[t]], {0, Infinity}]]];
    bases = Take[Select[bases, LeafCount[#] <= 45 && !FreeQ[#, x] &], UpTo[10]];
    roots = Table[TimeConstrained[Quiet[FindInstance[ReleaseHold[b] == 0, x, set]], .1, {}], {b, bases}];
    DeleteDuplicates[Select[Cases[roots, {r_Rule} :> {r}, {2}], FreeQ[#, _Real] &]]];
'''


def audit(session, case, native, wolfram, deadline):
    result = native.get('simplify') or {}
    if not result.get('complete') or not native.get('simplify_stable') or wolfram.get('stable') is False or wolfram.get('result') in (None, '$Aborted', '$Failed'):
        return {'domain': 'unverified', 'reason': 'incomplete or unstable answer'}
    try:
        value = native_result(result['value'])
        guards = held_conditions(result['conditions'])
    except (ValueError, SyntaxError, KeyError) as exc:
        return {'domain': 'unverified', 'reason': str(exc)}
    return session.run(CHECK + AUDIT + ENTIRE + f'''
        workloadSource = {wolfram_expression(case['wolfram'], held=True)};
        workloadNative = {value}; workloadGuards = {guards};
        workloadWolfram = {wolfram_expression(wolfram['result'], held=True)};
        workloadDomain = {assumptions(case)};
        workloadVars = {{{', '.join(case['domains'])}}};
        workloadAllowed = (TrueQ[Quiet[workloadDomain /. #]] &);
        workloadGeneric = Select[{probe_rules(case)}, workloadAllowed];
        workloadPoints = Select[DeleteDuplicates[Join[workloadGeneric,
            workloadAxisPoints[workloadGeneric, workloadVars], workloadPolePoints[workloadSource, workloadVars,
                {"Complexes" if list(case['domains'].values()) == ["Complexes"] else "Reals"}]]],
            workloadAllowed];
        verinEmit[TimeConstrained[Module[{{a, b, same}},
            a = suiteAudit[workloadSource, workloadNative, workloadGuards, workloadDomain, workloadPoints];
            b = suiteAudit[workloadSource, workloadWolfram, HoldComplete[{{}}], workloadDomain, workloadPoints];
            If[{str(not case['domains'] and not case['functions'])},
                If[workloadGuards === HoldComplete[{{}}], a = workloadClosedAudit[a, workloadSource, workloadNative]];
                b = workloadClosedAudit[b, workloadSource, workloadWolfram]];
            same = (a["status"] === b["status"] === "value-equal") && (
                (workloadSource === workloadNative === workloadWolfram && workloadGuards === HoldComplete[{{}}]) ||
                ({str(not case['domains'] and not case['functions'])}) ||
                ({str("ExtendedReals" not in case["domains"].values())} && workloadGuards === HoldComplete[{{}}] &&
                AllTrue[{{workloadSource, workloadNative,
                    workloadWolfram}}, workloadEntire]));
            <|"verin" -> a, "mathematica" -> b, "domain" -> Which[
              same, "same", MemberQ[{{a["status"], b["status"]}}, "wrong-value"], "wrong-value",
              MemberQ[{{a["status"], b["status"]}}, "extended-domain" | "lost-domain"], "differs from source",
              a["status"] === b["status"] === "value-equal", "no sampled difference", True, "unverified"]|>],
            8, <|"domain" -> "unverified", "reason" -> "audit timeout"|>]];
    ''', 10, deadline=deadline)[0]


def timing(row):
    wolfram = row['mathematica']
    m = [sample['seconds'] for sample in wolfram.get('samples', []) if not sample['aborted']]
    v = [n for n in row['verin'].get('wall_nanoseconds', []) if n is not None]
    return (1000 * statistics.median(m) if m else None, 1e-6 * statistics.median(v) if v else None)


def ranking(rows):
    """Separate exact-domain timings from probes, shifts of domain and timeouts."""
    groups = {label: [] for label in ('same domain', 'no sampled difference', 'not comparable')}
    for key, row in rows.items():
        m, v = timing(row)
        audit = row['audit']
        evidence = audit.get('domain', 'unverified')
        capped = any(n is not None and n * 1e-6 >= .99 * BUDGET_MS
                     for n in row['verin'].get('wall_nanoseconds', []))
        wolfram = row['mathematica']
        wolfram_capped = wolfram.get('result') == '$Aborted' or any(
            sample['aborted'] for sample in wolfram.get('samples', []))
        if not m or v is None or capped or wolfram_capped:
            group = 'not comparable'
        elif evidence == 'same':
            group = 'same domain'
        elif evidence == 'no sampled difference':
            group = evidence
        else:
            group = 'not comparable'
        groups[group].append(dict(key=key, mathematica_ms=m, verin_ms=v, evidence=evidence,
                                  ratio=v / m if m and v is not None and not wolfram_capped else None,
                                  capped=capped, mathematica_capped=wolfram_capped,
                                  source_verin=audit.get('verin', {}).get('status', '—'),
                                  source_mathematica=audit.get('mathematica', {}).get('status', '—')))
    for group in groups.values():
        group.sort(key=lambda r: (r['ratio'] is None, -(r['ratio'] or 0), r['key']))
    return groups


def report(output):
    data = json.loads(output.read_text())
    cases = {f"{c['id']}/{c['strategy']}": c for c in json.loads(FIXTURE.read_text())['cases']}
    print(f"# Real simplification comparisons\n\nLocked measurement time: {data['seconds']:.1f}/{PASS_LIMIT:g} s.")
    for revision, rows in data['revisions'].items():
        print(f'\n## {revision} ({len(rows)}/{len(cases)} pairs)')
        for title, group in ranking(rows).items():
            print(f'\n### {title.capitalize()} ({len(group)})\n\n'
                  '| Source | Pairing | Mathematica ms | Verin ms | V/M | Domain audit | Verin vs source | Mathematica vs source |')
            print('|---|---|---:|---:|---:|---|---|---|')
            for row in group:
                case = cases[row['key']]
                evidence = row['evidence'] + ('; Mathematica aborted' if row['mathematica_capped'] else '')
                m, v, ratio = (row[c] for c in ('mathematica_ms', 'verin_ms', 'ratio'))
                def number(x):
                    return f'{x:.4g}' if x is not None else '—'
                cap = '≥' if row['capped'] else ''
                pairing = f"{case['strategy']}/{MODES[case['strategy']]}"
                print(f"| `{case['site']}` | {pairing} | {number(m)} | {cap}{number(v)} | "
                      f"{cap if ratio is not None else ''}{number(ratio)} | {evidence} | "
                      f"{row['source_verin']} | {row['source_mathematica']} |")


def atomic_save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix('.tmp')
    temp.write_text(json.dumps(data, indent=2) + '\n', encoding='utf-8')
    temp.replace(path)


def run(options):
    # One file is one measurement budget, including retries and new builds.
    lock = hashlib.sha256(str(options.output.resolve()).encode()).hexdigest()[:16]
    with machine_lock(f'real-simplify-{lock}'):
        measure(options)


def measure(options):
    fixture = FIXTURE.read_bytes()
    cases = json.loads(fixture)['cases']
    cases = [case for case in cases if not options.only or any(
        term in case['families'] or term in case['id'] or term in case['site'] for term in options.only)]
    if not cases:
        raise SystemExit('no real simplify cases selected')
    sha = hashlib.sha256(fixture).hexdigest()
    data = (json.loads(options.output.read_text()) if options.output.exists()
            else dict(fixture=sha, seconds=0, revisions={}))
    if data['fixture'] != sha:
        raise SystemExit('fixture changed; use a new output file')
    settings = data.setdefault('settings', dict(repeats=options.repeats, budget_ms=BUDGET_MS,
                                                machine=platform.platform()))
    if settings['repeats'] != options.repeats or settings['budget_ms'] != BUDGET_MS:
        raise SystemExit('measurement settings changed; use the original repetitions and search budget')
    if options.mathematica_from == options.revision:
        raise SystemExit('the source of stored Mathematica observations must be another revision')
    reference = data['revisions'].get(options.mathematica_from, {})
    if options.mathematica_from and not reference:
        raise SystemExit('no stored Mathematica observations for that revision')
    rows = data['revisions'].setdefault(options.revision, {})
    budget = Budget(PASS_LIMIT, options.load)
    budget.used = data['seconds']
    def checkpoint():
        data['seconds'] = budget.used
        atomic_save(options.output, data)

    budget.checkpoint = checkpoint
    kernel_session = kernel.ScriptSession if options.script_kernel else kernel.Session
    with kernel_session() as session:
        for index, case in enumerate(cases):
            if budget.left <= 0:
                break
            key = f"{case['id']}/{case['strategy']}"
            row = rows.get(key)
            if options.refresh_audit and row is None:
                continue
            if row is not None and not options.refresh_audit and not (
                options.retry_errors and any(row[side].get('error') for side in ('verin', 'mathematica', 'audit'))
            ):
                continue
            with budget.sample(10 if options.refresh_audit else 68) as deadline:
                if deadline is None:
                    break
                if options.refresh_audit:
                    assert row is not None
                    updated = audit(session, case, row['verin'], row['mathematica'], deadline)
                    if updated.get('error') and not row['audit'].get('error'):
                        row['audit_refresh_error'] = updated['error']
                    else:
                        row.pop('audit_refresh_error', None)
                        row['audit'] = updated
                else:
                    def measure_native():
                        return verin.run(native_request(case, options.repeats),
                                         max(0, min(58, deadline - time.monotonic())), options.executable)

                    stored = reference.get(key, {}).get('mathematica', {})
                    if not stored.get('error') and (stored.get('samples') or stored.get('result') == '$Aborted'):
                        wolfram = stored
                        native = measure_native()
                    elif index % 2:
                        native = measure_native()
                        wolfram = wolfram_measure(session, case, options.repeats, deadline)
                    else:
                        wolfram = wolfram_measure(session, case, options.repeats, deadline)
                        native = measure_native()
                    checked = audit(session, case, native, wolfram, deadline)
                    row = rows[key] = dict(verin=native, mathematica=wolfram, audit=checked)
                    if wolfram is stored:
                        row['mathematica_from'] = options.mathematica_from
            checked = row['audit']
            checkpoint()
            m, v = timing(row)
            print(f'{key}: Mathematica {m} ms; Verin {v} ms; {checked.get("domain", checked)} '
                  f'({budget.used:.1f}/{budget.limit:g} s)', flush=True)
    if not options.refresh_audit and any(f"{case['id']}/{case['strategy']}" not in rows for case in cases):
        raise SystemExit('measurement cap reached; unmeasured rows are not wins')
