"""The call replay must not mistake unsupported or changed-domain answers for wins."""

import ast
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sympy_simplify_capture import Instrument, _BIND
from sympy_simplify_replay import Scalar, Untranslated, challenge, domain, literal_audit, rank


class CaptureTests(unittest.TestCase):
    def test_ordinary_caller_sensitive_calls_keep_their_frame(self):
        def bind(fn, *_):
            return fn

        tree = Instrument().visit(ast.parse('def f():\n    x = 23\n    return eval("x")'))
        scope = {_BIND: bind}
        exec(compile(ast.fix_missing_locations(tree), '<test>', 'exec'), scope)
        self.assertEqual(scope['f'](), 23)


class ReplayTests(unittest.TestCase):
    def test_same_printed_symbol_with_different_facts_is_not_conflated(self):
        form = Scalar()
        x = dict(type='Symbol', name='x', assumptions={'real': True})
        y = dict(type='Symbol', name='x', assumptions={'positive': True})
        vx, wx = form.forms(x)
        vy, wy = form.forms(y)
        self.assertNotEqual(vx, vy)
        self.assertNotEqual(wx, wy)
        self.assertEqual(form.forms(x), (vx, wx))
        self.assertEqual({name: domain(a) for name, a in form.symbols.values()},
                         {vx: 'Reals', vy: 'PositiveReals'})

    def test_replay_translates_only_exact_nsimplify_strings(self):
        answer = dict(type='Rational', numerator='3', denominator='5')
        base = dict(status='ok', operation='nsimplify', answer=answer)
        _, native, wolfram, reference = challenge(base | {'args': [dict(type='str', value=' -6/-10 ')]})
        self.assertEqual((native, wolfram, reference), ('(3/5)', 'Rational[3,5]', 'Rational[3,5]'))
        for value in ('1/0', '0.33333333', 'sin(1)', '1 + 2'):
            with self.subTest(value=value), self.assertRaises(Untranslated):
                challenge(base | {'args': [dict(type='str', value=value)]})

    def test_literal_audit_cannot_credit_a_wrong_or_guarded_answer(self):
        verin = dict(simplify=dict(complete=True, conditions=[], value='Rational(4,5)'))
        results = literal_audit('Rational[3,5]', 'Rational[3,5]', verin, {'result': '3/5'})
        self.assertEqual(results['verin']['status'], 'wrong-value')
        self.assertEqual(results['mathematica']['status'], 'value-equal')
        verin['simplify'].update(value='Rational(3,5)', conditions=['0 != 0'])
        self.assertIsNone(literal_audit('Rational[3,5]', 'Rational[3,5]', verin, {'result': '3/5'}))

    def test_unknown_head_does_not_become_an_opaque_mathematical_function(self):
        with self.assertRaisesRegex(Untranslated, 'exp_polar'):
            Scalar().forms(dict(type='exp_polar', args=[dict(type='Integer', value='1')]))

    def test_supported_input_can_be_compared_without_a_translated_reference(self):
        _, v, m, reference = challenge(dict(status='ok', args=[dict(type='Integer', value='4')],
                                           answer=dict(type='exp_polar', args=[])))
        self.assertEqual((v, m, reference), ('4', '4', None))

    def test_ranks_only_checked_equal_forms_and_separates_quality_from_clock(self):
        def trial(name, v_size, *, v='value-equal', m='value-equal', milliseconds=25):
            return dict(id=name, strategy='passes',
                        checks=dict(verin=dict(status=v, size=v_size),
                                    reference=dict(status='value-equal', size=3),
                                    mathematica=dict(status=m, size=5)),
                        verin=dict(wall_nanoseconds=[milliseconds * 10**6]),
                        mathematica=dict(samples=[dict(seconds=0.010, aborted=False)]))

        result = rank([trial('larger-than-both', 10), trial('smaller-than-both', 2),
                       trial('largest', 50), trial('wrong', 1, v='wrong-value'),
                       trial('hole-filler', 5, m='extended-domain'),
                       trial('same-as-mathematica', 5), trial('inconclusive', 30, v='unverified')])
        self.assertEqual([r['id'] for r in result['correctness']], ['wrong'])
        self.assertEqual([r['id'] for r in result['quality']],
                         ['largest', 'larger-than-both', 'hole-filler', 'same-as-mathematica'])
        self.assertEqual([r['id'] for r in result['clock']], ['same-as-mathematica'])
        # A saved winner disqualified by a new domain probe disappears even
        # from the signed timing report, which includes negative deltas.
        audited = result['clock'][0]
        audited['checks']['mathematica']['status'] = 'extended-domain'
        self.assertEqual(rank([audited])['timing'], [])


if __name__ == '__main__':
    unittest.main()
