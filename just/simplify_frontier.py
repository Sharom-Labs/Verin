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
COMPARABLE = {'value-equal', 'sampled'}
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
(* Only value size is compared. A local guard is reported and checked,
   but is not charged as a second piecewise partition. *)
suiteSize[HoldComplete[ConditionalExpression[x_, _]]] := suiteSize[HoldComplete[x]];
(* The cheap point evaluator does not always recognize exact poles at
   algebraic roots or at inverse trigonometric/exponential coordinates.
   Refine unresolved points and potential counterexamples, without deciding
   that a small nonzero number is zero. Bound this fallback at each point. *)
frontierExact[e_] := Quiet[FullSimplify[RootReduce[e], TimeConstraint -> .12]];
frontierZeroQ[e_] := With[{q = Quiet[e == 0]},
    If[BooleanQ[q], q, TrueQ[frontierExact[e] === 0]]];
frontierExactPole[h_] := MemberQ[Cases[h, Power[b_, e_] :>
    (NumericQ[b] && TrueQ[Quiet[Re[e] <= 0]] && frontierZeroQ[b]), {0, Infinity}], True];
(* Resolve the first active piecewise branch before testing its enclosing
   arithmetic. An inactive pole is not a source obstruction; an undefined
   ordered test is not False. Inspect shorter positions first so a nested
   branch is not visited before its enclosing branch selects it. *)
frontierAt[h_, exact_:False] := Module[{held = h, failure = False, pos, pw, n, i, test, selected, value},
    While[failure === False && !FreeQ[held, _Piecewise | _ConditionalExpression],
        pos = First[MinimalBy[Position[held, _Piecewise | _ConditionalExpression, {1, Infinity}], Length]];
        pw = Extract[held, pos, HoldComplete];
        If[MatchQ[pw, HoldComplete[ConditionalExpression[_, _]]],
            test = frontierAt[Extract[pw, {1, 2}, HoldComplete], exact];
            selected = Which[test === True, Extract[pw, {1, 1}, HoldComplete],
                test === False || comparisonUndefined[test], HoldComplete[Undefined],
                True, HoldComplete[$Failed]],
            n = Replace[pw, HoldComplete[Piecewise[{pairs___}, ___]] :> Length[HoldComplete[pairs]]];
            selected = If[MatchQ[pw, HoldComplete[Piecewise[_]]], HoldComplete[0], Extract[pw, {1, 2}, HoldComplete]];
            Do[test = frontierAt[Extract[pw, {1, 1, i, 2}, HoldComplete], exact];
                If[test === True, selected = Extract[pw, {1, 1, i, 1}, HoldComplete]; Break[]];
                If[test =!= False,
                    selected = If[comparisonUndefined[test], HoldComplete[Undefined], HoldComplete[$Failed]];
                    Break[]], {i, n}]];
        value = frontierAt[selected, exact];
        If[comparisonUndefined[value] || value === $Failed, failure = value,
            held = ReplacePart[held, pos -> value]]];
    If[failure =!= False, failure,
        If[suiteDefined[held] && !(exact && frontierExactPole[held]), Quiet[ReleaseHold[held]], Undefined]]];
frontierSheets[points_, vs_] := If[points === {} || vs === {}, {},
    With[{base = Select[Last[points], !MemberQ[vs, First[#]] &]},
        Table[Join[base, (# -> z & /@ vs)], {z, {-2, -2+I/7, -2-I/7}}]]];
frontierAxisPoints[points_, vs_] := If[points === {} || vs === {}, {},
    With[{base = Last[points], unit = Join[Select[Last[points], !MemberQ[vs, First[#]] &], (# -> 1 & /@ vs)]},
        Flatten[Table[Join[Select[p, First[#] =!= x &], {x -> z}],
            {p, {base,unit}}, {x, Take[vs,UpTo[4]]}, {z, {0,-1,Pi/2,I Pi/2,I Pi}}],2]]];
frontierAtPoint[source_, candidate_, guards_, sourceGuards_, point_, exact_] := Module[{a, b, g, sg, d},
    sg = Quiet[ReleaseHold[sourceGuards /. point]];
    g = Quiet[ReleaseHold[guards /. point]];
    If[exact, sg = (If[BooleanQ[#], #, frontierExact[#]] & /@ sg);
        g = (If[BooleanQ[#], #, frontierExact[#]] & /@ g)];
    a = If[MemberQ[sg, False], Undefined, frontierAt[source /. point, exact]];
    b = frontierAt[candidate /. point, exact];
    Which[
        !AllTrue[sg, BooleanQ], "unverified-point",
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
frontierProbe[source_, candidate_, guards_, sourceGuards_, point_] := Module[{verdict},
    verdict = frontierAtPoint[source, candidate, guards, sourceGuards, point, False];
    If[MemberQ[{"unverified-point", "unverified-guard", "wrong-value", "lost-domain", "extended-domain"}, verdict],
        TimeConstrained[frontierAtPoint[source, candidate, guards, sourceGuards, point, True], .55, verdict],
        verdict]];
frontierAudit[source_, candidate_, guards_, sourceGuards_, assumptions_, points_, closed_, finite_] := Module[
    {bindings, results, agree, evidence, domain, verdict, index},
    bindings = comparisonUnbound[{source,candidate,guards,sourceGuards} /. #] & /@ points;
    If[AnyTrue[bindings, # =!= {} &], Return[<|"status" -> "unbound", "missing" -> bindings|>]];
    results = frontierProbe[source, candidate, guards, sourceGuards, #] & /@ points;
    agree = Count[results, "agreement"];
    evidence = Which[
        agree > 0 && !MemberQ[results, "wrong-value" | "lost-domain"],
            If[suiteEqual[ReleaseHold[source], ReleaseHold[candidate], assumptions], "value-equal", "sampled"],
        closed && results === {"both-undefined"}, "empty-domain",
        True, "unverified"];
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
            candidate = native_result(value['value'], local_guards=True)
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
    reply = exchange(session, f'''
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
    if error := reply.get('error'):
        # The outer watchdog and an interrupted kernel provide no value or
        # domain evidence. Keep them distinct in the saved comparison.
        status = 'audit-timeout' if error == 'kernel timeout' else 'audit-error'
        return dict(reply, status=status)
    return reply


def measure_case(session, case, executable, index, previous=None, *, reaudit=False, reuse_audits=True):
    row = {k: case[k] for k in ('id', 'origin', 'source', 'expression', 'domains', 'families')}
    previous = previous or {}
    for key in ('version', 'audit_version'):
        if key in previous:
            row[key] = previous[key]
    if reaudit:
        treatments = [(name, None) for name in ('verin', *MODES)]
        for name, _ in treatments:
            row[name] = previous[name].copy()
    else:
        treatments = [('verin', lambda: native(case, executable))]
        for mode in MODES:
            saved = previous.get(mode, {})
            if saved.get('result') and saved.get('sample') and not saved['sample']['aborted']:
                row[mode] = saved.copy()
                if not reuse_audits or status(saved) in RETRY:
                    treatments.append((mode, None))
            else:
                treatments.append((mode, lambda m=mode: reference(session, case, m)))
    startup_error = None

    def ensure_kernel(*, audit_only=False):
        nonlocal startup_error
        if startup_error:
            raise KernelUnavailable(startup_error)
        try:
            row['audit_version' if audit_only else 'version'] = boot(session)
        except KernelUnavailable as exc:
            startup_error = str(exc)
            raise

    for name, measure in treatments[::(-1 if index % 2 else 1)]:
        if measure is None:
            continue
        try:
            if name != 'verin':
                ensure_kernel()
            row[name] = measure()
        except KernelUnavailable as exc:
            row[name] = {'error': str(exc)}
    for name, measure in treatments:
        old = previous.get(name, {})
        failed = row[name].get('error')
        if failed and name in MODES and (old.get('sample') or {}).get('aborted'):
            # An interrupted retry did not supersede a measured timeout.
            row[name] = old.copy() | {'last_retry_error': failed}
        elif failed:
            row[name]['audit'] = {'status': 'measurement-error', 'reason': failed}
            continue
        if name in MODES and (row[name].get('sample') or {}).get('aborted'):
            row[name]['audit'] = {'status': 'timeout'}
            continue
        if (not reaudit and reuse_audits and name == 'verin' and
                old.get('simplify') == row[name].get('simplify') and
                'audit' in old and status(old) not in RETRY):
            row[name]['audit'] = old['audit']
            continue
        try:
            ensure_kernel(audit_only=measure is None or 'version' in row)
            row[name]['audit'] = audit(session, case, row[name], is_native=name == 'verin')
        except KernelUnavailable as exc:
            row[name]['audit'] = {'status': 'audit-error', 'reason': str(exc)}
    return row


def status(result):
    return result['audit'].get('status', 'audit-error')


def size_eligible(row, mode):
    reference = row[mode]
    verdict = status(reference)
    return status(row['verin']) in COMPARABLE and (
        verdict in COMPARABLE or (verdict == 'extended-domain'
                                  and reference['audit'].get('value_evidence') in COMPARABLE))


def compare_sizes(row):
    for mode in MODES:
        a, b = (row[name]['audit'].get('size') for name in ('verin', mode))
        delta = a - b if a is not None and b is not None and size_eligible(row, mode) else None
        row[mode]['size_delta'] = delta
        row[mode]['verin_size'] = ('unmeasured' if delta is None else 'larger' if delta > 0
                                   else 'smaller' if delta < 0 else 'same')


def milliseconds(result, name):
    if name == 'verin':
        values = result.get('wall_nanoseconds', [])
        return statistics.median(values) / 1e6 if values else None
    sample = result.get('sample') or {}
    # Display charged time even for censored calls. The audit status marks
    # them as timeouts, so they are never successful size comparisons.
    return 1e3 * sample['seconds'] if sample else None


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
    lines += ['', '## Family ranking', '', 'Known reference domain extensions count only in the size comparison '
              'on the shared domain. The excess columns sum the extra Verin leaves in larger comparisons '
              'without a witnessed domain difference. They do not count smaller answers as offsets. '
              'Families are ordered by this excess against Simplify. Family tags may overlap.', '',
              '| Family | Inputs | Larger / same / smaller vs Simplify | '
              'Larger / same / smaller vs FullSimplify | Excess vs Simplify | Excess vs FullSimplify |',
              '|---|---:|---:|---:|---:|---:|']
    summaries = []
    for family in {f for row in rows for f in row['families']}:
        members = [r for r in rows if family in r['families']]
        counts, excess = [], []
        for mode in MODES:
            ds = []
            extra = 0
            for row in members:
                reference = row[mode]
                delta = reference['size_delta']
                if delta is None or not size_eligible(row, mode):
                    continue
                ds.append(delta)
                if status(reference) != 'extended-domain':
                    extra += max(0, delta)
            counts.append(' / '.join(map(str, (sum(d > 0 for d in ds), ds.count(0), sum(d < 0 for d in ds)))))
            excess.append(extra)
        summaries.append((excess, family, len(members), counts))
    for excess, family, total, counts in sorted(summaries, key=lambda x: (-x[0][0], x[1])):
        lines.append(f'| {family} | {total} | {counts[0]} | {counts[1]} | {excess[0]} | {excess[1]} |')
    lines += ['', '## Per-input timings and checks', '', '| Input | Verin ms / audit | Simplify ms / audit | '
              'FullSimplify ms / audit | Verin size minus Simplify / FullSimplify |', '|---|---|---|---|---|']
    for row in rows:
        entries = []
        for name in ('verin', *MODES):
            t = milliseconds(row[name], name)
            entries.append(f'{t:.3f} / {status(row[name])}' if t is not None else f'— / {status(row[name])}')
        sizes = [row[m]['size_delta'] if size_eligible(row, m) else None for m in MODES]
        lines.append(f'| {row["id"]} | {" | ".join(entries)} | {" / ".join(str(d) if d is not None else "—" for d in sizes)} |')
    return '\n'.join(lines) + '\n'


def auditor_digest():
    # Translations, probe selection and Wolfram's prelude also affect checks.
    here = Path(__file__)
    sources = ('mathematica_kernel.py', 'mathematica_real_simplify.py', 'mathematica_simplify.py',
               'mathematica_verin.py', 'sympy_simplify_replay.py')
    digests = [hashlib.sha256(path.read_bytes()).digest()
               for path in (here, *(here.with_name(name) for name in sources))]
    return hashlib.sha256(b''.join(digests)).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--executable', type=Path, default=verin.EXECUTABLE)
    parser.add_argument('--revision', required=True, help='revision of the sweep executable')
    parser.add_argument('--only', action='append', default=[], help='select input IDs by substring')
    parser.add_argument('--retry-errors', action='store_true')
    saved_mode = parser.add_mutually_exclusive_group()
    saved_mode.add_argument('--reuse-references', type=Path,
                            help='reuse a prior panel’s completed Wolfram measurements; reuse their audits only under the same auditor')
    saved_mode.add_argument('--reaudit', type=Path,
                            help='verify a prior panel under this auditor without changing its results or timings')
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
                    auditor=auditor_digest(), cap=CAP)
    previous = {}
    reuse_audits = True
    if args.reuse_references:
        saved_bytes = args.reuse_references.read_bytes()
        saved = json.loads(saved_bytes)
        if any(saved['metadata'].get(key) != metadata[key] for key in ('fixture', 'cap')):
            parser.error('reference reuse requires the same workload and cap')
        previous = saved['rows']
        reuse_audits = saved['metadata'].get('auditor') == metadata['auditor']
        metadata['reference_panel'] = hashlib.sha256(saved_bytes).hexdigest()
    elif args.reaudit:
        saved_bytes = args.reaudit.read_bytes()
        saved = json.loads(saved_bytes)
        if any(saved['metadata'].get(key) != metadata[key]
               for key in ('fixture', 'cap', 'revision', 'executable')):
            parser.error('re-audit requires the same workload, cap, revision and executable')
        previous = saved['rows']
        metadata['reaudited_from'] = hashlib.sha256(saved_bytes).hexdigest()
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
            if args.reaudit and case_id not in previous:
                parser.error(f're-audit needs the recorded results for {case_id}')
            pending.append((i, case, prior))
    start = 0
    while start < len(pending):
        # Keep the same kernel for a short batch under one shared reservation.
        # Close before waiting for the next reservation or a quiet machine.
        with kernel.measurement(args.load), kernel.Session() as session:
            until = time.monotonic() + 30
            for i, case, prior in pending[start:start + 8]:
                case_id = case['id']
                row = measure_case(session, case, executable, i, prior or previous.get(case_id),
                                   reaudit=bool(args.reaudit), reuse_audits=prior is not None or reuse_audits)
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
