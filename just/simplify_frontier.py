# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Measure default Verin simplify, Simplify and FullSimplify on a fixed panel."""

import argparse
import hashlib
import json
import statistics
import subprocess
import time
from collections import Counter
from pathlib import Path

import mathematica_kernel as kernel
import mathematica_verin as verin
from mathematica_real_simplify import ENTIRE, assumptions, atomic_save, probe_rules
from mathematica_simplify import CHECK, held_conditions, wolfram_expression
from simplify_frontier_cases import panel
from sympy_simplify_replay import AUDIT, native_result

CAP = 5
MODES = ('Simplify', 'FullSimplify')
BAD = {'wrong-value', 'lost-domain', 'extended-domain'}
RETRY = {'measurement-error', 'audit-error', 'audit-timeout', 'timeout', 'untranslated'}

# Numerical agreement is separate from exact symbolic agreement. In
# particular, no finite sample establishes equality of the domains.
SAMPLED = r'''
(* InputForm inserts a leading 1 for x's reciprocal but not for x^(-1).
   Verin also spells the imaginary unit as its exact principal half power.
   Normalize these serialization aliases, not general identities. *)
suiteSize[HoldComplete[Times[1, x_]]] := suiteSize[HoldComplete[x]];
suiteSize[HoldComplete[Power[n_Integer, -1]]] /; n != 0 := 1;
suiteSize[HoldComplete[Power[-1, Rational[1, 2]]]] := 1;
(* Resolve the first active piecewise branch before testing its enclosing
   arithmetic. An inactive pole is not a source obstruction; an undefined
   ordered test is not False. Inspect shorter positions first so a nested
   branch is not visited before its enclosing branch selects it. *)
frontierAt[h_] := Module[{held = h, failure = False, pos, pw, n, i, test, selected, value},
    While[failure === False && !FreeQ[held, _Piecewise],
        pos = First[MinimalBy[Position[held, _Piecewise, {1, Infinity}], Length]];
        pw = Extract[held, pos, HoldComplete];
        n = Replace[pw, HoldComplete[Piecewise[{pairs___}, ___]] :> Length[HoldComplete[pairs]]];
        selected = If[MatchQ[pw, HoldComplete[Piecewise[_]]], HoldComplete[0], Extract[pw, {1, 2}, HoldComplete]];
        Do[test = frontierAt[Extract[pw, {1, 1, i, 2}, HoldComplete]];
            If[test === True, selected = Extract[pw, {1, 1, i, 1}, HoldComplete]; Break[]];
            If[test =!= False,
                selected = If[comparisonUndefined[test], HoldComplete[Undefined], HoldComplete[$Failed]];
                Break[]], {i, n}];
        value = frontierAt[selected];
        If[comparisonUndefined[value] || value === $Failed, failure = value,
            held = ReplacePart[held, pos -> value]]];
    If[failure =!= False, failure, If[suiteDefined[held], Quiet[ReleaseHold[held]], Undefined]]];
frontierSheets[points_, vs_] := If[points === {} || vs === {}, {},
    With[{base = Select[Last[points], !MemberQ[vs, First[#]] &]},
        Table[Join[base, (# -> z & /@ vs)], {z, {-2, -2+I/7, -2-I/7}}]]];
frontierAxisPoints[points_, vs_] := If[points === {} || vs === {}, {},
    With[{base = Last[points], unit = Join[Select[Last[points], !MemberQ[vs, First[#]] &], (# -> 1 & /@ vs)]},
        Flatten[Table[Join[Select[p, First[#] =!= x &], {x -> z}],
            {p, {base,unit}}, {x, Take[vs,UpTo[4]]}, {z, {0,-1,Pi/2,I Pi/2,I Pi}}],2]]];
frontierProbe[source_, candidate_, guards_, sourceGuards_, point_] := Module[{a, b, g, d},
    a = If[MemberQ[Quiet[ReleaseHold[sourceGuards /. point]], False], Undefined,
        frontierAt[source /. point]];
    b = frontierAt[candidate /. point];
    g = Quiet[ReleaseHold[guards /. point]];
    Which[
        suiteFinite[a] && (comparisonUndefined[b] || MemberQ[g, False]), "lost-domain",
        comparisonUndefined[a] && suiteFinite[b] && AllTrue[g, TrueQ], "extended-domain",
        suiteFinite[a] && suiteFinite[b] && !AllTrue[g, TrueQ], "unverified-guard",
        suiteFinite[a] && suiteFinite[b],
            If[a === b, Return["agreement"]];
            If[BooleanQ[a] || BooleanQ[b], Return["wrong-value"]];
            d = Quiet[a-b];
            If[MatchQ[d, _Integer | _Rational], Return[If[d === 0, "agreement", "wrong-value"]]];
            d = Quiet[N[d,70]];
            With[{scale = Max[1,Abs[N[a,70]],Abs[N[b,70]]]},
                Which[!comparisonFinite[d], "unverified-point",
                    TrueQ[Abs[d] <= 10^-45 scale], "agreement",
                    TrueQ[Abs[d] > 10^-35 scale], "wrong-value",
                    True, "unverified-point"]],
        comparisonUndefined[a] && (comparisonUndefined[b] || MemberQ[g, False]), "both-undefined",
        True, "unverified-point"]];
frontierAudit[source_, candidate_, guards_, sourceGuards_, assumptions_, points_, closed_, finite_] := Module[
    {bindings, results, agree, evidence, domain, verdict, index},
    bindings = comparisonUnbound[{source,candidate,guards,sourceGuards} /. #] & /@ points;
    If[AnyTrue[bindings, # =!= {} &], Return[<|"status" -> "unbound", "missing" -> bindings|>]];
    results = frontierProbe[source, candidate, guards, sourceGuards, #] & /@ points;
    agree = Count[results, "agreement"];
    evidence = If[agree > 0 && !MemberQ[results, "wrong-value" | "lost-domain"],
        If[suiteEqual[ReleaseHold[source], ReleaseHold[candidate], assumptions], "value-equal", "sampled"],
        "unverified"];
    verdict = SelectFirst[{"wrong-value", "lost-domain", "extended-domain", "unverified-guard"},
        MemberQ[results, #] &, If[MemberQ[results, "unverified-point"], "unverified-point", evidence]];
    domain = Which[
        MemberQ[results, "lost-domain" | "extended-domain"], "differs",
        MemberQ[results, "unverified-guard" | "unverified-point"], "unresolved",
        closed && Length[points] > 0, "checked",
        guards === sourceGuards === HoldComplete[{}] &&
            (source === candidate || (finite && AllTrue[{source,candidate},workloadEntire])), "checked",
        agree > 0, "sampled",
        True, "unresolved"];
    index = FirstPosition[results, verdict, Missing[]];
    <|"status" -> verdict, "value_evidence" -> evidence, "domain_evidence" -> domain,
      "probes" -> Length[points], "agree" -> agree,
      "both_undefined" -> Count[results, "both-undefined"],
      "unresolved" -> Count[results, "unverified-point"],
      "witness" -> If[MissingQ[index], Null, ToString[Extract[points,index],InputForm]]|>];
'''


def exchange(session, code, timeout=CAP, *, startup=False):
    deadline = time.monotonic() + (60 if startup else timeout)
    result = session.run(code, timeout, deadline=deadline)
    return result[-1] if result else {'error': 'no Wolfram result'}


class KernelUnavailable(RuntimeError):
    pass


def boot(session):
    if session.process is not None and session.process.poll() is None:
        return session.frontier_version
    reply = exchange(session, CHECK + AUDIT + ENTIRE + SAMPLED + 'verinEmit[<|"version" -> $Version|>];',
                     startup=True)
    if 'version' not in reply:
        session.close()
        raise KernelUnavailable(f'Wolfram startup did not complete: {reply}')
    session.frontier_version = reply['version']
    return session.frontier_version


def reference(session, case, mode):
    extra = ', TimeConstraint -> 4.4' if mode == 'FullSimplify' else ''
    return exchange(session, f'''
        frontierInput = {wolfram_expression(case['wolfram'])};
        {{samples, answer}} = verinMeasure[{mode}[frontierInput, Assumptions -> {assumptions(case)}{extra}],
            1, 0, 4.5, 4.5];
        verinEmit[<|"sample" -> First[samples], "result" -> ToString[answer, InputForm]|>];
    ''')


def native(case, executable):
    request = dict(operation='simplify', expressions=[case['expression']], strategy='passes',
                   symbol_domains=case['domains'], functions=case['functions'],
                   call_timeout=4.5, repeats=1, warm_up=False)
    return verin.run(request, timeout=CAP, executable=executable)


def audit(session, case, result, *, is_native):
    try:
        if is_native:
            value = result['simplify']
            if not value['complete']:
                return {'status': 'incomplete'}
            # An unrecognized nested guard must not silently disappear during translation.
            if '.assume(' in value['value']:
                return {'status': 'untranslated', 'reason': 'nested guard'}
            candidate = native_result(value['value'])
            guards = held_conditions(value['conditions'])
        else:
            if result['sample']['aborted']:
                return {'status': 'timeout'}
            candidate = wolfram_expression(result['result'], held=True)
            guards = 'HoldComplete[{}]'
    except (SyntaxError, KeyError, ValueError) as exc:
        return {'status': 'untranslated', 'reason': str(exc)}
    domains = case['domains']
    variables = ', '.join(domains)
    complex_variables = ', '.join(x for x, domain in domains.items() if domain == 'Complexes')
    closed = str(not domains and not case['functions'])
    finite = str('ExtendedReals' not in domains.values())
    targeted = ','.join('{' + ','.join(f'{x}->({v})' for x, v in p.items() if x in domains) + '}'
                        for p in case.get('probes', []))
    return exchange(session, f'''
        workloadDomain = {assumptions(case)};
        fSource = {wolfram_expression(case['wolfram'], held=True)};
        fOutput = {candidate}; fGuards = {guards};
        fSourceGuards = {held_conditions(case.get('source_conditions', []))};
        fVars = {{{variables}}};
        fGeneric = {probe_rules(case)};
        fTargeted = Flatten[Table[Join[DeleteCases[p, r_Rule /; MemberQ[First /@ q, First[r]]], q],
            {{p, Take[fGeneric, UpTo[1]]}}, {{q, {{{targeted}}}}}], 1];
        fPoints = Select[DeleteDuplicates[Join[fGeneric, fTargeted, frontierAxisPoints[fGeneric, fVars],
            frontierSheets[fGeneric, {{{complex_variables}}}], workloadPolePoints[fSource, fVars, {"Complexes" if list(domains.values()) == ['Complexes'] else "Reals"}]]],
            Function[point, TrueQ[Quiet[workloadDomain /. point]]]];
        verinEmit[TimeConstrained[Join[<|"input_size" -> suiteSize[fSource], "size" -> suiteSize[fOutput]|>,
            frontierAudit[fSource, fOutput, fGuards, fSourceGuards, workloadDomain, fPoints, {closed}, {finite}]], 4.4,
            <|"status" -> "audit-timeout"|>]];
    ''')


def measure_case(session, case, executable, index, previous=None):
    row = {k: case[k] for k in ('id', 'origin', 'source', 'expression', 'domains', 'families')}
    previous = previous or {}
    if 'version' in previous:
        row['version'] = previous['version']
    for mode in MODES:
        if mode in previous and status(previous[mode]) not in RETRY:
            row[mode] = previous[mode].copy()
    treatments = [('verin', lambda: native(case, executable)),
                  *((mode, lambda m=mode: reference(session, case, m)) for mode in MODES if mode not in row)]
    startup_error = None

    def ensure_kernel():
        nonlocal startup_error
        if startup_error:
            raise KernelUnavailable(startup_error)
        try:
            row['version'] = boot(session)
        except KernelUnavailable as exc:
            startup_error = str(exc)
            raise

    for name, measure in treatments[::(-1 if index % 2 else 1)]:
        try:
            if name != 'verin':
                ensure_kernel()
            row[name] = measure()
        except KernelUnavailable as exc:
            row[name] = {'error': str(exc)}
    for name, _ in treatments:
        if row[name].get('error'):
            row[name]['audit'] = {'status': 'measurement-error', 'reason': row[name]['error']}
            continue
        old = previous.get(name, {})
        if (name == 'verin' and old.get('simplify') == row[name].get('simplify') and
                'audit' in old and status(old) not in RETRY):
            row[name]['audit'] = old['audit']
            continue
        try:
            ensure_kernel()
            row[name]['audit'] = audit(session, case, row[name], is_native=name == 'verin')
        except KernelUnavailable as exc:
            row[name]['audit'] = {'status': 'audit-error', 'reason': str(exc)}
    return row


def compare_sizes(row):
    for mode in MODES:
        a, b = (row[name]['audit'].get('size') for name in ('verin', mode))
        delta = a - b if a is not None and b is not None else None
        row[mode]['size_delta'] = delta
        row[mode]['verin_size'] = ('unmeasured' if delta is None else 'larger' if delta > 0
                                   else 'smaller' if delta < 0 else 'same')


def status(result):
    return result['audit'].get('status', 'audit-error')


def milliseconds(result, name):
    if name == 'verin':
        values = result.get('wall_nanoseconds', [])
        return statistics.median(values) / 1e6 if values else None
    sample = result.get('sample') or {}
    return 1e3 * sample['seconds'] if sample and not sample['aborted'] else None


def report(rows):
    lines = ['# Scalar simplification frontier', '']
    for engines, title in ((('verin',), 'Verin'), (MODES, 'Mathematica')):
        lines += [f'## {title} correctness witnesses', '']
        bad = [(row, name) for row in rows for name in engines if status(row[name]) in BAD]
        lines.extend(f'- `{r["id"]}` ({name}): {status(r[name])} at {r[name]["audit"].get("witness", "unavailable")}'
                     for r, name in bad)
        if not bad:
            lines.append(f'No witnessed {title} value or domain changes.')
        lines.append('')
    lines += ['## Audit coverage', '', '| Engine | Outcomes |', '|---|---|']
    for name in ('verin', *MODES):
        counts = Counter(status(row[name]) for row in rows)
        lines.append(f'| {name} | ' + ', '.join(f'{label}: {count}' for label, count in sorted(counts.items())) + ' |')
    lines += ['', '## Family ranking', '', 'Known domain extensions are ranked only for value size on the shared '
              'domain; they are not domain-preserving simplifications.', '',
              '| Family | Inputs | Larger / same / smaller vs Simplify | '
              'Larger / same / smaller vs FullSimplify |', '|---|---:|---:|---:|']
    summaries = []
    for family in {f for row in rows for f in row['families']}:
        subset = [r for r in rows if family in r['families']]
        counts = []
        for mode in MODES:
            ds = [r[mode]['size_delta'] for r in subset if r[mode]['size_delta'] is not None
                  and status(r['verin']) in ('value-equal', 'sampled')
                  and (status(r[mode]) in ('value-equal', 'sampled') or
                       (status(r[mode]) == 'extended-domain' and
                        r[mode]['audit'].get('value_evidence') in ('value-equal', 'sampled')))]
            counts.append((sum(d > 0 for d in ds), sum(d == 0 for d in ds), sum(d < 0 for d in ds)))
        summaries.append((counts, family, len(subset)))
    for counts, family, total in sorted(summaries, key=lambda x: (-x[0][0][0], x[1])):
        lines.append(f'| {family} | {total} | {" / ".join(map(str, counts[0]))} | {" / ".join(map(str, counts[1]))} |')
    lines += ['', '## Per-input timings and checks', '', '| Input | Verin ms / audit | Simplify ms / audit | '
              'FullSimplify ms / audit | Verin size minus Simplify / FullSimplify |', '|---|---|---|---|---|']
    for row in rows:
        entries = []
        for name in ('verin', *MODES):
            t = milliseconds(row[name], name)
            entries.append(f'{t:.3f} / {status(row[name])}' if t is not None else f'— / {status(row[name])}')
        sizes = [row[m]['size_delta'] for m in MODES]
        lines.append(f'| {row["id"]} | {" | ".join(entries)} | {" / ".join(str(d) if d is not None else "—" for d in sizes)} |')
    return '\n'.join(lines) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--executable', type=Path, default=verin.EXECUTABLE)
    parser.add_argument('--revision', required=True, help='revision of the sweep executable')
    parser.add_argument('--only', action='append', default=[], help='select input IDs by substring')
    parser.add_argument('--retry-errors', action='store_true')
    parser.add_argument('--reuse-references', type=Path,
                        help='reuse a prior panel’s Wolfram results and audits of identical Verin values and conditions')
    parser.add_argument('--load', type=float, default=8)
    args = parser.parse_args()
    cases = list(panel())
    executable = args.executable.resolve(strict=True)
    if len(cases) < 150 or len({case['id'] for case in cases}) != len(cases):
        parser.error('expected at least 150 distinct case IDs')
    with executable.open('rb') as binary:
        executable_hash = hashlib.file_digest(binary, 'sha256').hexdigest()
    metadata = dict(revision=subprocess.check_output(['git', 'rev-parse', args.revision], text=True).strip(),
                    executable=executable_hash,
                    fixture=hashlib.sha256(json.dumps(cases, sort_keys=True).encode()).hexdigest(),
                    auditor=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), cap=CAP)
    previous = {}
    if args.reuse_references:
        saved = json.loads(args.reuse_references.read_text())
        if any(saved['metadata'].get(key) != metadata[key] for key in ('fixture', 'auditor', 'cap')):
            parser.error('reference reuse requires the same workload, auditor and cap')
        previous = saved['rows']
        metadata['reference_panel'] = saved['metadata']['executable']
    data = json.loads(args.output.read_text()) if args.output.exists() else dict(metadata=metadata, rows={})
    if data['metadata'] != metadata:
        parser.error('the executable, workload, or auditor changed; use another output')
    args.output.parent.mkdir(parents=True, exist_ok=True)
    names = ('verin', *MODES)
    pending = []
    for i, case in enumerate(cases):
        case_id = case['id']
        if args.only and not any(s in case_id for s in args.only):
            continue
        prior = data['rows'].get(case_id)
        if not prior or (args.retry_errors and any(status(prior[n]) in RETRY for n in names)):
            pending.append((i, case, prior))
    start = 0
    while start < len(pending):
        # Keep the same kernel for a short batch under one shared reservation.
        # Close before waiting for the next reservation or a quiet machine.
        with kernel.measurement(args.load), kernel.Session() as session:
            until = time.monotonic() + 30
            for i, case, prior in pending[start:start + 8]:
                case_id = case['id']
                row = measure_case(session, case, executable, i, prior or previous.get(case_id))
                if prior:
                    # Do not lose completed sides while retrying a failure.
                    row = {**prior, **row}
                    for name in names:
                        if status(row[name]) in RETRY and status(prior[name]) not in RETRY:
                            row[name] = prior[name]
                compare_sizes(row)
                data['rows'][case_id] = row
                atomic_save(args.output, data)
                args.output.with_suffix('.md').write_text(report(list(data['rows'].values())), encoding='utf-8')
                print(f'{len(data["rows"])}/{len(cases)} {case_id}: ' + ', '.join(status(row[n]) for n in names), flush=True)
                start += 1
                if time.monotonic() >= until or kernel.busy_reason(args.load):
                    break


if __name__ == '__main__':
    main()
