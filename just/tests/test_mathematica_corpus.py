"""Offline tests for the accepted Wolfram input and benchmark request subset."""

import gzip
import io
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from xml.sax.saxutils import quoteattr

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from machine_lock import machine_lock
from mathematica_corpus import extract, stratified
from mathematica_corpus_coverage import rank_coverage
from mathematica_corpus_sources import rubi_cases, stack_cases
from mathematica_corpus_syntax import UnsupportedSyntax, candidate, wolfram
from mathematica_corpus_translate import UnsupportedOperation, translate


class CorpusTests(unittest.TestCase):
    def test_expired_lock_wait_does_not_enter_measurement(self):
        with TemporaryDirectory() as directory, patch('machine_lock._lock_path',
                                                       return_value=Path(directory) / 'shared.lock'):
            with machine_lock('mathematica'):
                with self.assertRaises(TimeoutError):
                    with machine_lock('mathematica', deadline=0):
                        self.fail('a busy kernel cannot take measurements after the deadline')
            with machine_lock('mathematica'):
                pass  # A timed-out waiter must not interfere with later runs.

    def test_extract_only_complete_display_calls_and_keep_attribution(self):
        body = ('<p>Inline <code>Sum[n,{n,1,4}]</code></p>'
                '<pre><code>Plot[Sin[x],{x,0,1}]</code></pre>'
                '<pre><code>Integrate[x,\n {x,0,2}]</code></pre>'
                '<pre><code>f = x^2; D[f,x]</code></pre>')
        posts = io.StringIO(f'<posts><row Id="42" Body={quoteattr(body)}/></posts>')
        row, = extract(posts)
        self.assertEqual((row['post_id'], row['block'], row['head']), (42, 2, 'Integrate'))

    def test_comments_grouping_and_implicit_multiplication(self):
        expr = candidate('D[-2 x^2 (* c (* nested *) *), {x,2}]')
        request = translate(expr)
        self.assertEqual(request['derivative_order'], 2)
        self.assertEqual(request['expressions'], ['((-2)*(vc78^2))'])

    def test_never_forward_evaluator_syntax_or_undefined_state(self):
        for source in ('Simplify[Get[filename]]', 'D[Global`x,x]', 'Solve[x=2,x]',
                       'Simplify[x] // Print', 'Eigenvalues[m]', 'Integrate[f[x],x]',
                       'D[x,x];', 'Simplify[%]', 'Solve[x_ == 2,x]'):
            with self.subTest(source=source), self.assertRaises(UnsupportedSyntax):
                candidate(source)
        self.assertNotIn('Global`Get', wolfram(candidate('D[Get^2,Get]')))

    def test_untranslated_options_are_not_silently_ignored(self):
        for source in ('Solve[x^2 == 1,x,Reals]', 'Simplify[Sqrt[x^2],x>0]',
                       'Limit[1/x, x->0]'):
            with self.subTest(source=source), self.assertRaises(UnsupportedOperation):
                translate(candidate(source))

    def test_ode_dependent_function_must_be_declared(self):
        self.assertIn('System`Derivative', wolfram(candidate("DSolve[y'[x]==y[x],y,x]")))
        with self.assertRaises(UnsupportedSyntax):
            candidate("DSolve[z'[x]==y[x],y,x]")

    def test_stratified_sample_includes_rare_operation(self):
        data = [{'head': 'Det'}] + [{'head': 'Integrate'}] * 50
        sampled = list(stratified(data, 42))
        self.assertCountEqual([r['head'] for r in sampled[:2]], ['Det', 'Integrate'])
        self.assertCountEqual([r['head'] for r in sampled], [r['head'] for r in data])

    def test_rank_counts_real_demand_without_treating_missing_references_as_verin_gaps(self):
        inputs = [
            {'post_id': 4, 'block': 1, 'source': 'Reduce[x>1,x]'},
            {'post_id': 7, 'block': 1, 'source': 'Reduce[x^2<4,x]'},
            {'post_id': 8, 'block': 1, 'digest': 'a', 'source': 'Det[{{1,2},{3,4}}]'},
            {'post_id': 9, 'block': 1, 'digest': 'b', 'source': 'Det[{{0,1},{1,0}}]'},
        ]
        observed = [
            {'post_id': 4, 'block': 1, 'status': 'unsupported'},
            {'post_id': 8, 'block': 1, 'digest': 'a', 'status': 'unsupported', 'reason': 'Wolfram reference: timeout'},
        ]
        reduce, determinant = rank_coverage(inputs, observed, references=[
            {'digest': 'a', 'status': 'timeout'}, {'digest': 'b', 'status': 'ok'},
        ])
        self.assertEqual(reduce['function'], 'Reduce')
        self.assertEqual(reduce['forms'][0]['known_unsupported'], 2)
        self.assertEqual(reduce['counts']['unsupported'], 1)
        self.assertNotIn('known_unsupported', determinant['counts'])
        self.assertEqual(determinant['counts']['no_wolfram_reference'], 1)
        self.assertEqual(determinant['counts']['not_compared'], 1)
        self.assertEqual(determinant['counts']['reference_timeout'], 1)
        self.assertEqual(determinant['counts']['reference_ok'], 1)

    def test_rubi_fixture_keeps_provenance_and_expected_answer_local(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / 'powers.json'
            path.write_text(json.dumps({'tests': [
                {'id': 'power', 'expression': ['Power', 'x', 2], 'variable': 'x',
                 'expected_result': ['Divide', ['Power', 'x', 3], 3]},
                {'id': 'unrecognized', 'expression': ['Get', 'x'], 'variable': 'x'},
            ]}), encoding='utf-8')
            row, = rubi_cases(Path(directory))
            self.assertEqual(row['case_id'], 'powers.json#power')
            self.assertEqual(row['fixture_answer'][0], 'Divide')
            self.assertEqual(translate(candidate(row['source']))['operation'], 'integrate')

    def test_stack_shard_accepts_pure_wolfram_sequences_but_not_package_state(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            with gzip.open(root / 'data.jsonl.gz', 'wt', encoding='utf-8') as stream:
                for row in (
                    {'lang': 'Mathematica', 'path': 'examples.m', 'repo_name': 'a/b',
                     'hexsha': 'abc', 'content': '(* demo *) Expand[(x+1)^2]; D[Sin[x],x];'},
                    {'lang': 'Mathematica', 'path': 'package.wl', 'repo_name': 'a/b',
                     'hexsha': 'abc', 'content': 'f = x^2; D[f,x];'},
                    {'lang': 'Python', 'path': 'wrong.wl', 'repo_name': 'c/d',
                     'content': 'D[x^2,x]'},
                    {'lang': 'MATLAB', 'path': 'examples.m', 'repo_name': 'c/d',
                     'hexsha': 'abc', 'content': 'D[x^2,x]'},
                ):
                    stream.write(json.dumps(row) + '\n')
            first, second = stack_cases(root)
            self.assertEqual((first['head'], second['head']), ('Expand', 'D'))
            self.assertEqual((first['case_id'], second['case_id']),
                             ('a/b/examples.m@abc#1', 'a/b/examples.m@abc#2'))


if __name__ == '__main__':
    unittest.main()
