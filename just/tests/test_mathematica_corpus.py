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
from mathematica_corpus import comparison, extract, stratified
from mathematica_corpus_answers import ConditionalAnswer, IncompleteAnswer, engine_answer
from mathematica_corpus_coverage import rank_coverage
from mathematica_corpus_numeric import verdict as numeric_verdict
from mathematica_corpus_sources import rubi_cases, stack_cases
from mathematica_corpus_syntax import UnsupportedSyntax, candidate, parse, validate, wolfram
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

    def test_derivatives_keep_component_shape_and_follow_input_order(self):
        components = translate(candidate('D[D[{x^3 y^2, x y^3}, {x,2}], y]'))
        self.assertEqual(components['variables'], ['vc78', 'vc79'])
        self.assertEqual(components['derivative_orders'], [2, 1])
        self.assertEqual(len(components['expressions']), 2)
        self.assertTrue(components['list_result'])
        jacobian = translate(candidate('D[{x^2, y}, {{y,x}}]'))
        self.assertEqual(jacobian['operation'], 'jacobian')
        self.assertEqual(jacobian['matrix'], [['(vc78^2)'], ['vc79']])
        self.assertEqual(jacobian['variables'], ['vc79', 'vc78'])

    def test_unsupported_derivative_specs_cannot_turn_into_scalar_derivatives(self):
        for source in ('D[x^n, {x,n}]', 'D[x^n, {x,701}, {x,300}]',
                       'D[{{x,y}}, {{x,y}}]', 'D[{x,y}, {{x,y},2}]'):
            with self.subTest(source=source), self.assertRaises(UnsupportedOperation):
                translate(candidate(source))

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
        for source in ('Solve[x^2 == 1,x,Assumptions -> x>0]', 'Simplify[Sqrt[x^2],Direction -> 1]',
                       'Limit[1/x, x->0, GenerateConditions -> True]'):
            with self.subTest(source=source), self.assertRaises(UnsupportedOperation):
                translate(candidate(source))

    def test_explicit_default_domains_and_matrix_right_side(self):
        self.assertEqual(translate(candidate('Solve[x^2 == 1,x,Reals]'))['symbol_domains'],
                         {'vc78': 'Reals'})
        self.assertEqual(translate(candidate('Limit[1/x, x->0]'))['side'], 'right')
        self.assertEqual(translate(candidate('Limit[1/x, x->0,Direction->1]'))['side'], 'left')
        self.assertEqual(translate(candidate('Product[k,{k,4}]'))['lower'], '1')
        self.assertEqual(translate(candidate('LinearSolve[{{1,2},{3,4}},{5,6}]'))['right_side'],
                         [['5'], ['6']])
        null_space = translate(candidate('NullSpace[{{1}}]'))
        self.assertTrue(null_space['list_result'])
        self.assertEqual(engine_answer('[]'), ('{}', []))
        self.assertEqual(engine_answer('[Vector(2, -1)]'), ('{System`List[2,(-1)]}', []))

    def test_nsolve_uses_closed_exact_equations_and_respects_the_requested_domain(self):
        request = translate(candidate('NSolve[{x^2==2, y==x}, {y,x}, Reals]'))
        self.assertEqual(request['operation'], 'solve')
        self.assertEqual(request['variables'], ['vc79', 'vc78'])
        self.assertEqual(request['symbol_domains'], {'vc79': 'Reals', 'vc78': 'Reals'})
        self.assertTrue(request['numeric_solution_points'])
        for source in ('NSolve[x==a,x]', 'NSolve[x^2==2,x,WorkingPrecision->30]',
                       'NSolve[x>0,x]'):
            with self.subTest(source=source), self.assertRaises(UnsupportedOperation):
                translate(candidate(source))
        with self.assertRaises(UnsupportedSyntax):
            candidate('NSolve[x==2.5,x]')

    def test_numeric_solution_matching_uses_whole_enclosures_and_both_point_sets(self):
        answer = ('{{vc79 -> -2.5*^1, vc78 -> 0.3 + 2.*I},'
                  '{vc78 -> 0.3 + 2.*I, vc79 -> -25.}}')
        inside = [[["2999999999999/10000000000000", "3000000000001/10000000000000"],
                   ["2", "2"]], [["-25", "-25"]]]
        outside = [[["0", "0"], ["2", "2"]], [["-25", "-25"]]]
        straddling = [[["29/100", "31/100"], ["2", "2"]], [["-25", "-25"]]]
        for boxes, expected in (([inside], 'agrees'), ([outside], 'disagrees'),
                                ([straddling], 'inconclusive'), ([], 'disagrees'),
                                ([inside, outside], 'disagrees'),
                                ([inside, inside], 'inconclusive')):
            with self.subTest(expected=expected, boxes=boxes):
                self.assertEqual(numeric_verdict(answer, json.dumps({'numeric_solution': boxes}),
                                                 ['vc78', 'vc79']), expected)
        for ref, output, error in (
            ('{{vc78 -> 2.}}', {'numeric_solution': [inside]}, UnsupportedSyntax),
            (answer, {'numeric_solution': [[[["1", "0"]], [["-25", "-25"]]]]}, UnsupportedSyntax),
            (answer, 'ImageSet(vc78, vc78)', IncompleteAnswer),
        ):
            with self.subTest(ref=ref, output=output), self.assertRaises(error):
                text = output if isinstance(output, str) else json.dumps(output)
                numeric_verdict(ref, text, ['vc78', 'vc79'])

    def test_predicate_simplification_preserves_equations_and_boolean_equivalence(self):
        expr = candidate('FullSimplify[x <= 2 && x != 0, Assumptions -> x == 1]')
        request = translate(expr)
        self.assertEqual(request['assumption'], '(vc78 = 1)')
        self.assertEqual(request['expressions'], ['((vc78 <= 2) ∧ (vc78 != 0))'])
        _, _, proof, premise, _ = comparison(expr, request, 'True', 'True')
        self.assertIn('Equivalent[r,c]', proof)
        self.assertEqual(premise, '(Global`vc78==1)')

    def test_reduce_compares_real_interval_predicates_with_endpoint_openness(self):
        expr = candidate('Reduce[(1+x^3)/x<0, x, Reals]')
        request = translate(expr)
        self.assertTrue(request['real_solution_predicate'])
        r, c, proof, _, _ = comparison(
            expr, request, 'Inequality[-1, Less, vc78, Less, 0]',
            json.dumps({'real_solution': 'Integer(-1).less_than(vc78) & vc78.less_than(0)'}),
        )
        self.assertEqual(r, 'System`And[System`Less[(-1),Global`vc78],System`Less[Global`vc78,0]]')
        self.assertIn('System`Less[Global`vc78,0]', c)
        self.assertIn('Equivalent[r,c]', proof)
        self.assertEqual(engine_answer('Condition.true'), ('System`True', []))
        with self.assertRaises(UnsupportedSyntax):
            comparison(expr, request, 'Inequality[-1, Times, vc78]',
                       json.dumps({'real_solution': 'True'}))

    def test_reduce_case_comparison_requires_coverage_for_all_free_parameters(self):
        expr = candidate('Reduce[a*x == 1, x]')
        request = translate(expr)
        answer = 'vc61 != 0 && vc78 == 1/vc61'
        engine = {'case_solution': 'vc61.not_equal_to(0) & vc78.equal_to(1/vc61)',
                  'case_coverage': 'vc61.not_equal_to(0) | vc61.equal_to(0)'}
        ref, got, proof, _, _ = comparison(expr, request, answer, json.dumps(engine))
        self.assertIn('Global`vc61', ref)
        self.assertIn('System`Unequal[Global`vc61,0]', got)
        self.assertEqual(proof.count('Apply[ForAll, {{Global`vc78,Global`vc61}'), 2)
        self.assertIn('If[TrueQ[Resolve', proof)
        self.assertIn('System`Equal[Global`vc61,0]', proof)
        self.assertIn('Equivalent[r,c]', proof)
        engine['case_coverage'] = 'Condition.true.assume(vc61.not_equal_to(0))'
        with self.assertRaises(ConditionalAnswer):
            comparison(expr, request, answer, json.dumps(engine))
        engine.update(case_coverage='True', case_solution='vc78.equal_to(_0)')
        with self.assertRaisesRegex(IncompleteAnswer, 'unbound symbol'):
            comparison(expr, request, answer, json.dumps(engine))

    def test_reduce_reference_keeps_every_clause_of_a_long_finite_relation(self):
        expr = candidate('Reduce[x^2+y^2==1,{x,y},Integers]')
        request = translate(expr)
        # A wide disjunction is not deep syntax. Conjunctions must stay
        # inside their respective branches rather than leaking across them.
        alternatives = ' || '.join(f'(vc78 == {i} && vc79 == 0)' for i in range(60))
        reference, _, _, _, _ = comparison(
            expr, request, alternatives, 'solution(Tuple(), Tuple(), FiniteSet())',
        )
        self.assertEqual(reference.count('System`And['), 60)
        self.assertIn('System`And[(Global`vc78==59),(Global`vc79==0)]', reference)

    def test_reduce_compares_finite_tuples_as_a_predicate(self):
        expr = candidate('Reduce[{x==y,y==3}, {y,x}, Reals]')
        request = translate(expr)
        self.assertEqual(request['operation'], 'solve')
        self.assertEqual(request['variables'], ['vc79', 'vc78'])
        ref, points, proof, _, _ = comparison(
            expr, request, 'vc78 == 3 && vc79 == 3', 'solution(Tuple(), Tuple(), FiniteSet(Tuple(3, 3)))',
        )
        self.assertEqual(points, 'System`List[System`List[3,3]]')
        self.assertIn('Global`vc78', ref)
        self.assertIn('MapThread[Equal, {{Global`vc79,Global`vc78}, #}]', proof)
        self.assertIn('Apply[ForAll, {{Global`vc79,Global`vc78}', proof)
        self.assertIn('Element[Global`vc79, System`Reals]', proof)
        self.assertIn('Equivalent[r, points]', proof)
        with self.assertRaises(IncompleteAnswer):
            comparison(expr, request, 'True', 'solution(Tuple(), Tuple(), ImageSet(x, x))')

    def test_reduce_infers_variables_only_without_binders(self):
        request = translate(candidate('Reduce[y==2 && x==y]'))
        self.assertEqual(request['variables'], ['vc79', 'vc78'])
        for source in ('Reduce[Sum[k,{k,n}]==0]', 'Reduce[x==y,x,Integers]'):
            with self.subTest(source=source), self.assertRaises(UnsupportedOperation):
                translate(candidate(source))

    def test_reduce_real_domain_binds_parameters_without_solving_for_them(self):
        expr = candidate('Reduce[x == y, x, Reals]')
        request = translate(expr)
        self.assertEqual(request['variables'], ['vc78'])
        self.assertEqual(request['symbol_domains'], {'vc78': 'Reals', 'vc79': 'Reals'})
        _, _, proof, _, _ = comparison(
            expr, request, 'vc78 == vc79', 'solution(Tuple(), Tuple(), FiniteSet(vc79))',
        )
        self.assertIn('MapThread[Equal, {{Global`vc78}, #}]', proof)
        self.assertIn('Apply[ForAll, {{Global`vc78,Global`vc79}', proof)
        self.assertIn('Element[Global`vc79, System`Reals]', proof)
        self.assertIn('Reals]], Indeterminate', proof)

        mixed = candidate('Reduce[x > 0 && x == y, x]')
        mixed_request = translate(mixed)
        self.assertEqual(mixed_request['symbol_domains'], {'vc78': 'Reals'})
        _, _, proof, _, _ = comparison(
            mixed, mixed_request, 'vc78 == vc79 && vc78 > 0',
            'solution(Tuple(), Tuple(), FiniteSet(vc79))',
        )
        self.assertIn('Apply[ForAll, {{Global`vc78,Global`vc79}', proof)
        self.assertNotIn('Element[Global`vc79, System`Reals]', proof)
        self.assertIn('Complexes]], Indeterminate', proof)

    def test_explicit_elimination_projects_only_complete_finite_tuples(self):
        source = 'x == 2 && y^2 == 1, x, {y}'
        tuples = 'solution(Tuple(), Tuple(), FiniteSet(Tuple(2,-1), Tuple(2,1)))'
        for head, reference in [('Solve', '{{vc78->2}}'), ('Reduce', 'vc78 == 2')]:
            with self.subTest(head=head):
                expr = candidate(f'{head}[{source}]')
                request = translate(expr)
                self.assertEqual(request['variables'], ['vc78', 'vc79'])
                self.assertEqual(request['retained_variables'], ['vc78'])
                _, points, proof, _, _ = comparison(expr, request, reference, tuples)
                self.assertEqual(points, '{2}')
                self.assertNotIn('Global`vc79', proof)
                for incomplete in ('ImageSet(vc79, vc79)', 'FiniteSet(Tuple(2))',
                                   'FiniteSet(Tuple(vc79, 1))',
                                   'FiniteSet(Tuple(2, solve(vc79)))'):
                    with self.subTest(set=incomplete), self.assertRaises(IncompleteAnswer):
                        comparison(expr, request, reference, incomplete)
                with self.assertRaises(ConditionalAnswer):
                    comparison(expr, request, reference,
                               'FiniteSet(Tuple(2, Integer(1).assume(vc79.not_equal_to(0))))')
        with self.assertRaises(UnsupportedOperation):
            translate(candidate('Solve[x == y, x, {x}]'))

    def test_solve_infers_free_variables_in_elementary_formulas(self):
        request = translate(candidate('Solve[y == 0 && x^2 == -1]'))
        self.assertEqual(request['variables'], ['vc79', 'vc78'])
        real = translate(candidate('Solve[x^2 == 2, Reals]'))
        self.assertEqual(real['symbol_domains'], {'vc78': 'Reals'})
        for source in ('Solve[Sin[1] == 0]', 'Solve[Sum[k,{k,n}] == 0]'):
            with self.subTest(source=source), self.assertRaises(UnsupportedOperation):
                translate(candidate(source))

    def test_nsolve_accepts_bare_polynomial_residuals_with_inferred_variables(self):
        request = translate(candidate('NSolve[{x + 2*y - 5, y - x + 1}]'))
        self.assertEqual(request['variables'], ['vc78', 'vc79'])
        self.assertEqual(request['expressions'], ['((vc78+(2*vc79))-5)', '((vc79-vc78)+1)'])
        self.assertTrue(request['numeric_solution_points'])
        with self.assertRaises(UnsupportedOperation):
            translate(candidate('NSolve[Sin[x], x]'))

    def test_generic_complex_solve_selects_complete_points_only_off_polynomial_exceptions(self):
        expr = candidate('Solve[a*x == b, x]')
        request = translate(expr)
        reference = '{{vc78 -> vc62/vc61}}'
        output = ('solution(Tuple(), Tuple(), Piecewise('
                  '(ImageSet(vc78, vc78), vc61.equal_to(0) & vc62.equal_to(0)), '
                  '(FiniteSet(vc62/vc61), vc61.not_equal_to(0)), '
                  '(FiniteSet(99), Condition.true)))')
        _, points, proof, _, _ = comparison(expr, request, reference, output)
        self.assertEqual(points, 'System`List[(Global`vc62/Global`vc61)]')
        self.assertIn('PolynomialQ[#, {Global`vc61,Global`vc62}] && Expand[#] =!= 0', proof)
        self.assertIn('Implies[And @@ ((# != 0 &) /@ ps)', proof)
        self.assertIn('Equivalent[refPoints, gotPoints]', proof)
        for unsupported in (
            output.replace('vc61.equal_to(0)', 'vc61.less_than(0)', 1),
            output.replace('FiniteSet(vc62/vc61)', 'solve(vc78)'),
            output.replace('vc61.not_equal_to(0)', 'vc78.not_equal_to(0)'),
        ):
            with self.subTest(output=unsupported), self.assertRaises(IncompleteAnswer):
                comparison(expr, request, reference, unsupported)
        with self.assertRaises(UnsupportedOperation):
            comparison(expr, request, '{{vc78 -> vc79}}', output)
        self.assertNotIn('generic_solve_parameters', translate(candidate('Solve[a*x == b, x, Reals]')))

    def test_solve_lowers_conjoined_vector_equations_componentwise(self):
        request = translate(candidate('Solve[{2*{x,y}+{1,2}=={5,8} && z==x-y}, {x,y,z}, Reals]'))
        self.assertEqual(request['expressions'], ['(((2*vc78)+1)-5)', '(((2*vc79)+2)-8)',
                                                  '(vc7a-(vc78-vc79))'])
        self.assertEqual(request['variables'], ['vc78', 'vc79', 'vc7a'])
        self.assertEqual(request['symbol_domains'], dict.fromkeys(request['variables'], 'Reals'))

    def test_solve_preserves_restrictions_alongside_vector_equalities(self):
        request = translate(candidate('Solve[2*{x,y}=={4,6} && x>0 && Element[y,Integers], {x,y}]'))
        self.assertEqual(request['expressions'], ['((2*vc78)-4)', '((2*vc79)-6)'])
        self.assertEqual(request['restrictions'], ['(vc78 > 0)', '(vc79 ∈ Integers)'])
        self.assertEqual(request['symbol_domains'], {'vc78': 'Reals'})
        # The ordered value is real, not necessarily the symbol it depends on.
        complex_request = translate(candidate('Solve[x^2==-1 && x^2<0,x]'))
        self.assertNotIn('symbol_domains', complex_request)

    def test_solve_does_not_drop_branches_or_pair_unequal_shapes(self):
        for source in ('Solve[x==1 || x==2,x]', 'Solve[{x==1,x>0 || x<0},x]',
                       'Solve[{x,y}=={1},{x,y}]', 'Solve[{x}==1,x]'):
            with self.subTest(source=source), self.assertRaises(UnsupportedOperation):
                translate(candidate(source))

    def test_mapped_scalars_keep_symbol_names_and_function_meaning(self):
        request = translate(candidate('Simplify[Gamma[x] + Conjugate[z] + Binomial[x,2]]'))
        text, = request['expressions']
        self.assertIn('gamma(vc78)', text)
        self.assertIn('conjugate(vc7a)', text)
        self.assertIn('((vc78-0)/1)*((vc78-1)/2)', text)

    def test_scalar_calls_inside_other_calls_are_bound_in_dependency_order(self):
        request = translate(candidate('Integrate[D[Expand[(1+x)^2],x],x]'))
        expand, derivative = request['nested']
        self.assertEqual((expand['operation'], expand['bind']), ('expand', 'vcnested0'))
        self.assertEqual((derivative['operation'], derivative['expressions']), ('derivative', ['vcnested0']))
        self.assertEqual(request['expressions'], ['vcnested1'])

    def test_reference_pure_function_is_only_allowed_inside_restricted_root(self):
        answer = validate(parse('{Root[(2 - #1^3) &, 1, 0], 5!}', answer=True), answer=True)
        self.assertEqual(wolfram(answer), '{System`Root[((2-(#1^3)))&,1,0],System`Factorial[5]}')
        for text in ('Root[Get[x] + #1 &, 1]', 'Root[#1^x &,1]', 'Root[#1 &, x]', '{#1}'):
            with self.subTest(text=text), self.assertRaises(UnsupportedSyntax):
                validate(parse(text, answer=True), answer=True)
        with self.assertRaises(UnsupportedSyntax):
            candidate('Simplify[Root[#1^3-2 &,1]]')

    def test_answer_transport_never_evaluates_code_or_drops_guards(self):
        answer, guards = engine_answer('vc78.conjugate().assume(vc78.not_equal_to(0))')
        self.assertEqual(answer, 'System`Conjugate[Global`vc78]')
        self.assertEqual(guards, ['System`Unequal[Global`vc78,0]'])
        for text in ('__import__("os")', 'Expression.parse("Get[secret]")', 'Matrix(open(x))'):
            with self.subTest(text=text), self.assertRaises(UnsupportedSyntax):
                engine_answer(text)
        with self.assertRaises(IncompleteAnswer):
            engine_answer('Expression.parse("integral((t ↦ t), 0, 1)")')
        with self.assertRaises(UnsupportedOperation):
            expr = candidate('Simplify[Sin[x]]')
            comparison(expr, translate(expr), 'Sin[vc78]', 'sin(vc78).assume(vc78.not_equal_to(0))')

    def test_piecewise_transport_does_not_invent_a_default_or_drop_a_branch_guard(self):
        with self.assertRaises(ConditionalAnswer):
            engine_answer('Piecewise((1, vc78.not_equal_to(0)))')
        with self.assertRaises(ConditionalAnswer):
            engine_answer('Piecewise((vc78.assume(vc78.greater_than(1)), vc78.not_equal_to(0)), otherwise=0)')
        value, guards = engine_answer(
            'Piecewise((vc78.assume(vc78.not_equal_to(0)), vc78.not_equal_to(0)), otherwise=0)')
        self.assertEqual(value, 'System`Piecewise[{{Global`vc78,System`Unequal[Global`vc78,0]}},0]')
        self.assertEqual(guards, [])

    def test_comparison_uses_input_assumption_and_preserves_series_order(self):
        expr = candidate('Simplify[Sqrt[x^2],Assumptions->x>0]')
        _, _, _, premise, guards = comparison(expr, translate(expr), 'vc78',
                                                'vc78.assume(vc78.greater_than(0))')
        self.assertEqual(premise, '(Global`vc78>0)')
        self.assertEqual(guards, 'And[System`Greater[Global`vc78,0]]')
        expr = candidate('Series[Exp[x],{x,0,2}]')
        _, answer, proof, _, _ = comparison(expr, translate(expr),
            'SeriesData[vc78,0,{1,1,1/2},0,3,1]', '[1+vc78+vc78**2/2, Integer(2)]')
        self.assertTrue(answer.endswith('System`Identity[2]}'))
        self.assertIn('r[[5]]/r[[6]] === c[[2]]+1', proof)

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
            {'post_id': 7, 'block': 1, 'source': 'Reduce[x^2<4,{}]'},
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

    def test_answer_ranking_requires_successful_reference_and_groups_matrix_rhs(self):
        inputs = [dict(post_id=i, block=1, digest=d, source=source) for i, d, source in (
            (1, 'a', 'LinearSolve[{{1,2},{3,4}},{1,2}]'),
            (2, 'b', 'LinearSolve[{{1,2},{3,4}},{{1},{2}}]'),
            (3, 'c', 'Reduce[x>0,x]'), (4, 'd', 'Reduce[x<0,x]'),
        )]
        observed = [dict(row, status='unsupported') for row in inputs]
        result = rank_coverage(inputs, observed, references=[
            {'digest': 'a', 'status': 'ok'}, {'digest': 'b', 'status': 'ok'},
            {'digest': 'c', 'status': 'timeout'},
        ], by_answer=True)
        ranked, = result
        self.assertEqual((ranked['function'], ranked['counts']['unsupported_with_reference']), ('LinearSolve', 2))
        self.assertEqual({x['form'] for x in ranked['forms']},
                         {'numeric matrix; vector right side', 'numeric matrix; matrix right side'})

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
