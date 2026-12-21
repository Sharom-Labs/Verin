"""Offline tests for the accepted Wolfram input and benchmark request subset."""

import io
from pathlib import Path
import sys
import unittest
from xml.sax.saxutils import quoteattr

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from mathematica_corpus import extract, stratified
from mathematica_corpus_syntax import UnsupportedSyntax, candidate, wolfram
from mathematica_corpus_translate import UnsupportedOperation, translate


class CorpusTests(unittest.TestCase):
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


if __name__ == '__main__':
    unittest.main()
