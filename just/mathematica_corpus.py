# /// script
# requires-python = ">=3.10"
# dependencies = []
# ///
"""Extract, reference and compare local Mathematica Stack Exchange snippets."""

import argparse
from collections import defaultdict
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path
import random
import re
import sys
import time
import xml.etree.ElementTree as ET

from machine_lock import machine_lock

from mathematica_checks import _VERIN_ROOT_ORDER
from mathematica_corpus_answers import ConditionalAnswer, IncompleteAnswer, engine_answer
from mathematica_corpus_coverage import identity, rank_coverage
from mathematica_corpus_generic import finite_generic_branch, generic_proof
from mathematica_corpus_numeric import verdict as numeric_verdict
from mathematica_corpus_sources import rubi_cases, stack_cases
from mathematica_corpus_syntax import UnsupportedSyntax, candidate, parse, validate, wolfram
from mathematica_corpus_translate import UnsupportedOperation, translate
from mathematica_kernel import Session, busy_reason
from mathematica_verin import EXECUTABLE, run

DATASETS = Path.home() / 'ws' / 'symrs-agents' / 'datasets'
DEFAULT_DATA = DATASETS / 'stackexchange' / 'mathematica'
MAX_RUN = 7200
PER_CALL = 10
MEMORY_LIMIT = 256 * 1024 * 1024


class CodeBlocks(HTMLParser):
    """Collect display code only; inline mentions contribute no workloads."""

    def __init__(self):
        super().__init__()
        self.pre = self.code = False
        self.blocks = []

    def handle_starttag(self, tag, attrs):
        if tag == 'pre':
            self.pre = True
        elif tag == 'code' and self.pre:
            self.code = True
            self.blocks.append([])

    def handle_endtag(self, tag):
        if tag == 'pre':
            self.pre = self.code = False
        elif tag == 'code':
            self.code = False

    def handle_data(self, data):
        if self.code:
            self.blocks[-1].append(data)


def extract(posts):
    """One candidate per standalone code block; never execute post text."""
    events = ET.iterparse(posts, events=('start', 'end'))
    _, root = next(events)
    for event, element in events:
        if event != 'end' or element.tag != 'row':
            continue
        body = element.get('Body', '')
        if '<pre' in body:
            parser = CodeBlocks()
            parser.feed(body)
            parser.close()
            for index, parts in enumerate(parser.blocks, start=1):
                source = ''.join(parts).strip()
                try:
                    expr = candidate(source)
                except UnsupportedSyntax:
                    continue
                canonical = wolfram(expr)
                yield {'post_id': int(element.attrib['Id']), 'block': index, 'head': expr.name,
                       'digest': sha256(canonical.encode()).hexdigest(), 'source': source}
        root.clear()


def rows(path):
    with path.open(encoding='utf-8') as stream:
        for line in stream:
            yield json.loads(line)


def stratified(source, seed):
    """Select across operation heads before spending the budget on one head."""
    groups = defaultdict(list)
    for row in source:
        groups[row['head']].append(row)
    rng = random.Random(seed)
    for group in groups.values():
        rng.shuffle(group)
    while groups:
        for key in sorted(groups):
            yield groups[key].pop()
            if not groups[key]:
                del groups[key]


def emit(stream, row):
    print(json.dumps(row, ensure_ascii=True, separators=(',', ':')), file=stream, flush=True)


class CorpusSession(Session):
    """Bound kernel startup, gate waits and response reads by the run deadline."""

    def __init__(self, deadline):
        super().__init__()
        self.deadline = deadline

    def remaining(self):
        remaining = self.deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError('corpus run reached its wall-clock cap')
        return remaining

    def run(self, code, timeout):
        while True:
            while busy_reason(None):
                time.sleep(min(1, self.remaining()))
            with machine_lock('mathematica', deadline=self.deadline):
                if busy_reason(None):
                    continue
                self.remaining()
                return super().run(code, timeout, deadline=self.deadline)

    def check_ready(self):
        result = self.run('verinEmit[<|"version" -> $Version|>]', PER_CALL)
        if not result or not result[0].get('version'):
            raise RuntimeError('Wolfram kernel did not start; check the local kernel with wolframscript -local')


def kernel_row(kernel, code, timeout=PER_CALL + 2):
    for row in kernel.run(code, timeout):
        if row.get('error') == 'kernel exited':
            raise RuntimeError('Wolfram kernel exited; resume the corpus run after checking the local kernel')
        return row
    return {'error': 'no kernel result'}


def reference(kernel, row):
    expr = candidate(row['source'])
    body = wolfram(expr)
    return kernel_row(kernel, f'''
        Module[{{t, r, text}},
          {{t,r}} = AbsoluteTiming[MemoryConstrained[
            TimeConstrained[Quiet[{body}], {PER_CALL}, $Aborted], {MEMORY_LIMIT}, $MemoryLimit]];
          text = ToString[r, InputForm];
          verinEmit[<|"seconds" -> t, "version" -> $Version,
            "status" -> Which[r === $Aborted, "timeout", r === $MemoryLimit, "memory",
              r === $Failed || !FreeQ[r, Indeterminate], "failed",
              !FreeQ[r, _System`{expr.name}], "unevaluated", StringLength[text] > 8192, "oversize",
              True, "ok"], "answer" -> StringTake[text, UpTo[8192]]|>]];''')


def provenance(row):
    fields = ('post_id', 'block', 'head', 'digest', 'source_kind', 'case_id')
    return {key: row[key] for key in fields if key in row}


def compare(kernel, row, ref, executable):
    metadata = provenance(row)
    if not ref or ref.get('status') != 'ok':
        status = ref.get('status', 'kernel-error') if ref else 'missing'
        return dict(metadata, status='unsupported', reason=f'Wolfram reference: {status}')
    metadata['wolfram_seconds'] = ref['seconds']
    try:
        expr = candidate(row['source'])
        request = translate(expr)
    except UnsupportedOperation as e:
        return dict(metadata, status='unsupported', reason=str(e))
    except UnsupportedSyntax as e:
        return dict(metadata, status='translation-failed', reason=str(e))
    out = run(request, min(PER_CALL, kernel.remaining()), executable)
    if out.get('error') or not out.get('result'):
        return dict(metadata, status='unsupported', reason='no completed Verin result')
    metadata['verin_seconds'] = out['wall_nanoseconds'][0] / 1e9
    if metadata['verin_seconds']:
        metadata['wolfram_over_verin'] = ref['seconds'] / metadata['verin_seconds']
    try:
        if request.get('numeric_solution_points'):
            status = numeric_verdict(ref['answer'], out['result'], request['variables'])
            metadata['comparison'] = 'numerical-point-set'
            if status == 'inconclusive':
                return dict(metadata, status='unsupported', reason='ambiguous numerical point matching')
            return dict(metadata, status=status)
        r, c, proof, premise, guards = comparison(expr, request, ref['answer'], out['result'])
    except (ConditionalAnswer, IncompleteAnswer, UnsupportedOperation) as e:
        return dict(metadata, status='unsupported', reason=str(e))
    except UnsupportedSyntax as e:
        return dict(metadata, status='translation-failed', reason=str(e))
    if request.get('generic_solve_parameters'):
        metadata['comparison'] = 'generic-complex-point-set'
    indexed = 'Global`verinIndexedRoot[' in c
    preamble = _VERIN_ROOT_ORDER if indexed else ''
    result = kernel_row(kernel, f'''{preamble}
        Module[{{proof}},
          proof = TimeConstrained[Quiet[Catch[
            If[TrueQ[FullSimplify[{guards}, Assumptions -> {premise}]],
              Assuming[{premise}, With[{{r = {r}, c = {c}}}, {proof}]], Indeterminate],
            verinRootOrderFailure]], {PER_CALL}, Indeterminate];
          verinEmit[<|"status" -> Which[proof === True, "agrees", proof === False,
             "disagrees", True, "unsupported"]|>]];''')
    return dict(metadata, status=result.get('status', 'unsupported'))


def comparison(expr, request, reference_text, engine_text):
    """Prepare comparison from already computed answers; no kernel access."""
    predicate = bool(expr.name == 'Reduce' and engine_text.startswith('{')
                     and (request.get('real_solution_predicate') or request.get('reduce_case_predicate')))
    case_coverage = None
    if predicate:
        coverage_text = None
        try:
            payload = json.loads(engine_text)
            if request.get('reduce_case_predicate') and 'case_solution' in payload:
                engine_text = payload['case_solution']
                coverage_text = payload['case_coverage']
                if not isinstance(coverage_text, str):
                    raise TypeError('expected coverage in code form')
            elif request.get('real_solution_predicate'):
                engine_text = payload['real_solution']
            else:
                raise KeyError('solution predicate')
            if not isinstance(engine_text, str):
                raise TypeError('expected a predicate in code form')
        except (ValueError, KeyError, TypeError) as e:
            raise UnsupportedSyntax('malformed solution predicate') from e
        if coverage_text is not None:
            case_coverage, covered_guards = engine_answer(coverage_text)
            if covered_guards:
                raise ConditionalAnswer('guarded case coverage')
    variables = request.get('retained_variables', request.get('variables', []))
    projection = ((len(request['variables']), len(variables))
                  if 'retained_variables' in request else None)
    parameters = request.get('generic_solve_parameters')
    if parameters:
        c, polynomials = finite_generic_branch(engine_text, set(parameters))
        guards = []
    else:
        c, guards = engine_answer(engine_text, solve=expr.name in {'Solve', 'Reduce'} and not predicate,
                                  projection=projection)
    premise = 'True'
    if 'assumption' in request:
        node = expr.args[1]
        if node.name in ('Rule', '->'):
            node = node.args[1]
        premise = wolfram(node)
        if node.name == 'List':
            premise = f'And @@ {premise}'
    elif guards:
        raise UnsupportedOperation('guarded result without matching input assumptions')
    answer = validate(parse(reference_text, answer=True), answer=True)
    r = wolfram(answer, local_answer=True)
    if projection:
        removed = request['variables'][len(variables):]
        forms = (c, r) if expr.name == 'Reduce' else (c,)
        if any(re.search(rf'Global`{re.escape(name)}(?![A-Za-z0-9])', form)
               for form in forms for name in removed):
            raise IncompleteAnswer('projected result still refers to an eliminated variable')
    guard_test = 'And[' + ','.join(guards) + ']' if guards else 'True'
    if expr.name == 'Integrate' and 'lower' not in request:
        x = 'Global`' + request['variables'][0]
        proof = f'Simplify[D[r-c,{x}] == 0]'
    elif expr.name == 'Series':
        if answer.name != 'SeriesData' or len(answer.args) != 6:
            raise UnsupportedOperation('reference has no explicit series order')
        x, point = map(wolfram, expr.args[1].args[:2])
        proof = (f'If[Head[r] === SeriesData && ListQ[c] && Length[c] === 2, '
                 f'TrueQ[r[[1]] === {x} && r[[2]] === {point} && r[[5]]/r[[6]] === c[[2]]+1] '
                 '&& Simplify[Normal[r] == c[[1]]], Indeterminate]')
    elif expr.name == 'Eigenvalues':
        proof = ('If[VectorQ[r, NumericQ] && VectorQ[c, NumericQ], '
                 'Sort[RootReduce /@ r] === Sort[RootReduce /@ c], Indeterminate]')
    elif expr.name == 'LinearSolve':
        matrix, rhs = map(wolfram, expr.args)
        vector = all(item.name != 'List' for item in expr.args[1].args)
        expected = f'Transpose[{{{matrix}.r}}]' if vector else f'{matrix}.r'
        right = f'Transpose[{{{rhs}}}]' if vector else rhs
        proof = f'If[TrueQ[Simplify[{expected} == {right}]], Simplify[{matrix}.c == {right}], Indeterminate]'
    elif expr.name == 'NullSpace':
        matrix = wolfram(expr.args[0])
        # Normalize both current Vector results and the legacy columns.
        # Do not insist on the same basis ordering or normalization.
        proof = (f'With[{{b = If[c === {{}}, {{}}, Flatten /@ c], a = {matrix}}}, '
                 'With[{k = Length[First[a]]-MatrixRank[a]}, '
                 'If[k === 0, r === {} && b === {}, '
                 'Length[b] === k && Length[r] === k && MatrixRank[b] === k && '
                 'MatrixRank[r] === k && MatrixRank[Join[b,r]] === k && '
                 'TrueQ[Simplify[a.Transpose[b] == ConstantArray[0,{Length[a],k}]]]]]]')
    elif expr.name == 'Solve':
        if parameters:
            free = set(re.findall(r'Global`([A-Za-z][A-Za-z0-9]*)', r + c))
            if free - set(variables) - set(parameters):
                raise UnsupportedOperation('unbound symbol in generic Solve comparison')
            return r, c, generic_proof(variables, parameters, polynomials), premise, guard_test
        variables = '{' + ','.join('Global`' + var for var in variables) + '}'
        compare_points = ('Union[Map[RootReduce,cs,{2}]] === Union[Map[RootReduce,ms,{2}]]' if projection
                          else 'Sort[Map[RootReduce,cs,{2}]] === Sort[Map[RootReduce,ms,{2}]]')
        proof = (f'With[{{ms = ({variables} /. # &) /@ r, n = Length[{variables}]}}, '
                 'With[{cs = If[n === 1, If[ListQ[#], #, {#}] & /@ c, c]}, '
                 'If[ListQ[cs] && ListQ[r] && AllTrue[Join[cs,ms], '
                 '(Length[#] === n && VectorQ[#,NumericQ]) &], '
                 f'{compare_points}, Indeterminate]]]')
    elif expr.name == 'Reduce':
        scope = request.get('comparison_symbols', variables)
        if predicate:
            free = set(re.findall(r'Global`([A-Za-z][A-Za-z0-9]*)', c + (case_coverage or '')))
            if free - set(scope) - {'verinIndexedRoot', 'verinRootVariable'}:
                raise IncompleteAnswer('solution predicate contains an unbound symbol')
        variables = ['Global`' + name for name in variables]
        unknowns = '{' + ','.join(variables) + '}'
        symbols = '{' + ','.join('Global`' + name for name in scope) + '}'
        universe = 'Reals' if request.get('comparison_over_reals') else 'Complexes'
        domains = request.get('symbol_domains', {})
        memberships = [f'Element[Global`{var}, System`{region}]'
                       for var, region in domains.items() if var in scope]
        domain = 'And[' + ','.join(memberships) + ']'
        # Reduce returns a predicate, not a list of replacements. Turn the
        # complete finite tuple set into a predicate over the same variables.
        # Attach the quantifier after substitution: With must not rename bound
        # variables away from the symbols in the reference or point predicate.
        arity = len(variables)
        if case_coverage is not None:
            # A gap in the case partition makes the comparison inconclusive.
            covered = f'Resolve[Apply[ForAll, {{{symbols}, Implies[{domain}, {case_coverage}]}}], {universe}]'
            equivalent = f'Resolve[Apply[ForAll, {{{symbols}, Implies[{domain}, Equivalent[r,c]]}}], {universe}]'
            proof = f'If[TrueQ[{covered}], {equivalent}, Indeterminate]'
            return r, c, proof, premise, guard_test
        if predicate:
            proof = f'Resolve[Apply[ForAll, {{{symbols}, Implies[{domain}, Equivalent[r,c]]}}], Reals]'
            return r, c, proof, premise, guard_test
        proof = (f'With[{{cs = If[{arity} === 1, List /@ c, c]}}, '
                 f'If[ListQ[cs] && AllTrue[cs, (ListQ[#] && Length[#] === {arity}) &], '
                 f'With[{{points = Or @@ ((And @@ MapThread[Equal, {{{unknowns}, #}}]) & /@ cs)}}, '
                 f'Resolve[Apply[ForAll, {{{symbols}, Implies[{domain}, Equivalent[r, points]]}}], '
                 f'{universe}]], Indeterminate]]')
    elif request.get('condition_result'):
        proof = 'If[r === c, True, FullSimplify[Equivalent[r,c]]]'
    elif expr.name in {'Factor', 'Expand'}:
        # Equivalence alone would accept an unchanged input.
        proof = 'If[r === c, True, Indeterminate]'
    else:
        proof = 'If[r === c, True, Simplify[r == c]]'
    return r, c, proof, premise, guard_test


def replay(snippets, references, results, executable, deadline, count=None):
    """Recheck answer transport and, for numerical point sets, compare locally."""
    references = {row['digest']: row for row in references if row.get('status') == 'ok'}
    by_source = {(*identity(row), row.get('digest')): row for row in snippets}
    emitted = 0
    for row in results:
        if row['status'] not in {'unsupported', 'translation-failed'} or row['digest'] not in references:
            continue
        if (count is not None and emitted >= count) or time.monotonic() >= deadline:
            break
        source = by_source.get((*identity(row), row['digest']))
        if source is None:
            continue
        emitted += 1
        entry = dict(provenance(row), previous=row['status'])
        try:
            expr = candidate(source['source'])
            request = translate(expr)
        except UnsupportedOperation as e:
            yield dict(entry, status='unsupported-input', reason=str(e))
            continue
        except UnsupportedSyntax as e:
            yield dict(entry, status='input-translation-failed', reason=str(e))
            continue
        ref = references[row['digest']]['answer']
        out = run(request, max(0.01, min(1, deadline - time.monotonic())), executable)
        if out.get('error') or not out.get('result'):
            yield dict(entry, status='no-engine-result')
            continue
        try:
            if request.get('numeric_solution_points'):
                status = numeric_verdict(ref, out['result'], request['variables'])
                yield dict(entry, status='numerical-' + status)
                continue
            comparison(expr, request, ref, out['result'])
        except IncompleteAnswer as e:
            yield dict(entry, status='incomplete-engine-result', reason=str(e))
        except (ConditionalAnswer, UnsupportedOperation) as e:
            yield dict(entry, status='outside-comparison-contract', reason=str(e))
        except UnsupportedSyntax as e:
            yield dict(entry, status='answer-translation-failed', reason=str(e))
        else:
            if request.get('generic_solve_parameters'):
                entry['comparison'] = 'generic-complex-point-set'
            yield dict(entry, status='comparison-prepared')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--data', type=Path, default=DEFAULT_DATA)
    cli.add_argument('--source-kind', choices=['stackexchange', 'rubi', 'the-stack'], default='stackexchange')
    cli.add_argument('--rank-by-answer', action='store_true',
                     help='rank only observed unsupported forms with a successful cached reference')
    cli.add_argument('--observed', type=Path, help='reuse already compared rows in the coverage ranking')
    cli.add_argument('--output', type=Path, help='local data directory; defaults to DATA/corpus')
    cli.add_argument('--count', type=int, help='limit rows processed by this invocation')
    cli.add_argument('--sample-seed', type=int, help='round-robin samples by head using this seed')
    cli.add_argument('--seconds', type=float, default=MAX_RUN, help='wall cap, at most two hours')
    cli.add_argument('--executable', type=Path, default=EXECUTABLE)
    cli.add_argument('stage', choices=['extract', 'reference', 'compare', 'rank', 'replay'])
    args = cli.parse_args()
    if not 0 < args.seconds <= MAX_RUN or args.count is not None and args.count < 1:
        cli.error('require 0 < seconds <= 7200 and a positive count when specified')
    if args.source_kind != 'stackexchange' and (args.data == DEFAULT_DATA or args.output is None):
        cli.error('select the local input tree with --data and a separate dataset path with --output')
    output = args.output or args.data / 'corpus'
    if not output.resolve().is_relative_to(DATASETS.resolve()) and args.stage not in {'rank', 'replay'}:
        cli.error('write corpus artifacts under the local datasets directory')
    snippets, refs, results = (output / f'{name}.jsonl' for name in ('snippets', 'references', 'results'))
    if args.stage == 'replay':
        if not all(path.is_file() for path in (snippets, refs, results)):
            cli.error('replay needs the snippet, cached reference, and observed result files')
        if not args.executable.is_file():
            cli.error('replay needs a built sweep example; pass --executable')
        for row in replay(rows(snippets), rows(refs), rows(results), args.executable,
                          time.monotonic() + args.seconds, args.count):
            print(json.dumps(row))
        return
    if args.stage == 'rank':
        usage = args.data.parent / 'mathematica-function-usage.json'
        if not snippets.is_file():
            cli.error('extract the selected corpus before ranking it')
        frequency = json.loads(usage.read_text(encoding='utf-8')) if usage.is_file() else ()
        from itertools import chain

        observed = chain(rows(args.observed) if args.observed else (), rows(results) if results.exists() else ())
        print(json.dumps(rank_coverage(rows(snippets), observed, frequency,
                                       references=rows(refs) if refs.exists() else (),
                                       by_answer=args.rank_by_answer), indent=2))
        return
    output.mkdir(parents=True, exist_ok=True)
    if args.stage == 'extract':
        if not args.data.is_dir():
            cli.error(f'local input dataset not found: {args.data}')
        source = {'stackexchange': lambda: extract(args.data / 'Posts.xml'),
                  'rubi': lambda: rubi_cases(args.data), 'the-stack': lambda: stack_cases(args.data)}[args.source_kind]()
        destination, mode = snippets, 'w'
    else:
        source, mode = rows(snippets), 'a'
        destination = refs if args.stage == 'reference' else results
    done = {(*identity(r), r['digest']) for r in rows(destination)} if mode == 'a' and destination.exists() else set()
    references = {r['digest']: r for r in rows(refs)} if args.stage == 'compare' else {}
    cached = {r['digest']: r for r in rows(refs)} if args.stage == 'reference' and refs.exists() else {}
    if args.sample_seed is not None and args.stage == 'reference':
        source = stratified(source, args.sample_seed)
    if args.stage == 'compare' and not args.executable.is_file():
        cli.error('build the sweep example or pass --executable before comparing')
    total = 0
    with destination.open(mode, encoding='utf-8') as stream, CorpusSession(time.monotonic() + args.seconds) as kernel:
        try:
            if args.stage in {'compare', 'reference'}:
                kernel.check_ready()
            for row in source:
                key = (*identity(row), row['digest'])
                if key in done:
                    continue
                if args.stage == 'extract':
                    result = row
                elif args.stage == 'reference':
                    digest = row['digest']
                    if digest not in cached:
                        cached[digest] = reference(kernel, row)
                    result = {**cached[digest], **provenance(row)}
                else:
                    if row['digest'] not in references:
                        continue
                    result = compare(kernel, row, references[row['digest']], args.executable.resolve())
                emit(stream, result)
                total += 1
                if args.count is not None and total == args.count:
                    break
                kernel.remaining()
        except TimeoutError as error:
            print(error, file=sys.stderr)
        except (RuntimeError, BrokenPipeError) as error:
            cli.exit(1, f'{error}\n')
    print(f'{args.stage}: wrote {total} rows to {destination}', file=sys.stderr)


if __name__ == '__main__':
    main()
