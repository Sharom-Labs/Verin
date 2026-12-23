"""The offline report never labels an unchecked CAS result as a speed win."""

import sys
import time
import unittest
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import bench_mathematica as bench
from mathematica_checks import _solution_code, check_code as sweep_check_code
from mathematica_inputs import Random, multiply
from mathematica_kernel import Session
from mathematica_local_data import encode
from mathematica_report import ranked_gaps, report
from mathematica_verin import to_wolfram
from mathematica_workloads import translate
from mathematica_workload_run import _printed_tex, check_code
from sympy_simplify_replay import native_result


class ComparisonTests(unittest.TestCase):
    def test_kernel_exit_during_initialization_is_not_a_python_error(self):
        command = [sys.executable, '-c', 'import sys; sys.exit("startup failure")']
        for bounded, expected in [(False, 'kernel exited'), (True, 'kernel startup: kernel exited')]:
            with (self.subTest(bounded=bounded),
                  patch('mathematica_kernel.kernel_command', return_value=command),
                  patch('mathematica_kernel.wait_until_quiet'),
                  Session() as session):
                deadline = time.monotonic() + 5 if bounded else None
                result = session.run('1 + 1', 1, deadline=deadline)
            self.assertEqual(result, [{'error': expected, 'status': 1, 'diagnostic': 'startup failure'}])

    def test_dense_workload_inputs_preserve_signed_convolution(self):
        rng = Random(88)
        for sizes in [(64, 64), (65, 129), (257, 197)]:
            a, b = [[rng.integer(-16, 16) for _ in range(n)] for n in sizes]
            for leading in (-512, 0, 512):
                a[-1], b[-1] = leading, 63
                expected = [sum(a[i] * b[k - i]
                                for i in range(max(0, k - len(b) + 1), min(len(a), k + 1)))
                            for k in range(len(a) + len(b) - 1)]
                self.assertEqual(multiply(a, b), expected)

    def test_only_checked_timings_get_a_speed_verdict(self):
        sides = {"verin": {"instructions": 12}, "mathematica": {"instructions": 30}}
        for check in (True, False, None, 'Missing["untranslated"]'):
            with self.subTest(check=check):
                store = {"workloads": {"case": {**sides, "check": check}},
                         "sweeps": {"series": {"title": "Series", "rows": [{**sides, "check": check, "n": 1}]}}}
                self.assertEqual(report(store).count("2.5× faster"), 2 if check is True else 0)

    def test_unknown_integrals_cannot_be_timed_as_an_unrelated_case(self):
        self.assertIsNone(translate("integration::an_untranslated_integral"))

    def test_rational_matrix_answer_translates_as_nested_wolfram_lists(self):
        self.assertEqual(to_wolfram("matrix((Rational(1,2),), (0,))"),
                         "List[{Rational[1,2]},{0}]")
        self.assertEqual(to_wolfram("Matrix([[Rational(1, 2)], [0]])"),
                         "Identity[{{Rational[1,2]},{0}}]")

    def test_sign_code_keeps_the_receiver_and_surrounding_arithmetic(self):
        self.assertEqual(to_wolfram("abs(x) * x.sign()"), "Abs[x]*Sign[x]")
        self.assertEqual(to_wolfram("2 + (x**3 + x).sign()"), "2+Sign[(x^3+x)]")
        self.assertEqual(to_wolfram("1 + Function(\"f\", codomain=Complexes)(x).sign()"), "1+Sign[f[x]]")

    def test_piecewise_result_translates_inside_scalar_arithmetic(self):
        result = '2*Piecewise((x, x.greater_than(1)), otherwise=5)'
        self.assertEqual(native_result(result),
                         'ToExpression["2*(Piecewise[{{x,Greater[x, 1]}},5])", InputForm, HoldComplete]')

    def test_guarded_piecewise_value_keeps_its_restriction_in_the_selected_branch(self):
        output = 'Piecewise((1+Integer(0).assume(n.not_equal_to(0)), x.greater_than(0)), otherwise=3)'
        self.assertEqual(
            native_result(output, local_guards=True),
            'ToExpression["Piecewise[{{1+(ConditionalExpression[Identity[0],Unequal[n, 0]]),Greater[x, 0]}},3]",'
            ' InputForm, HoldComplete]',
        )

    def test_exact_solution_tuples_translate_indexed_roots_and_keep_their_indices(self):
        source = ('FiniteSet(Tuple(Expression.parse("root((t ↦ t⁵ − 2·t − 1), 4)"), '
                  '1 + Expression.parse("root((t ↦ t⁵ − 2·t − 1), 0)")))')
        self.assertEqual(_solution_code(source),
                         'List[List[verinIndexedRoot[verinRootVariable^5-2*verinRootVariable-1,4],'
                         '1+verinIndexedRoot[verinRootVariable^5-2*verinRootVariable-1,0]]]')
        with self.assertRaises(ValueError):
            _solution_code('FiniteSet(Tuple(Expression.parse("unsupported(x)")))')

    def test_a_partial_solution_is_not_compared_as_a_complete_finite_set(self):
        with self.assertRaises(ValueError):
            _solution_code('solution(Tuple(x), Tuple(x), union(FiniteSet(0), solve(x)))')

    def test_retry_replaces_only_the_requested_size(self):
        point = bench.sweep_point("expand_dense:60")
        older = {"n": 40, "check": True, "run": "old-run"}
        with TemporaryDirectory() as directory, patch.object(bench, "STORE", Path(directory) / "results.json"):
            bench.store_point("expand_dense", "Expand", older, "old-run", {"version": "old"})
            bench.store_point("expand_dense", "Expand", {"n": 60, "check": False}, "old-run", {"version": "old"})
            with patch.object(bench, "run_size", return_value={"n": 60, "check": True}):
                bench.retry_points(SimpleNamespace(point=[point], script_kernel=False), "retry", {"version": "new"})
            self.assertEqual(bench.load_store()["sweeps"]["expand_dense"]["rows"], [
                older, {"n": 60, "check": True, "run": "retry"},
            ])

    def test_interleaved_runs_keep_different_sizes_and_run_metadata(self):
        first = SimpleNamespace(point=[bench.sweep_point("expand_dense:40"),
                                       bench.sweep_point("expand_dense:80")], script_kernel=False)
        second = SimpleNamespace(point=[bench.sweep_point("expand_dense:60")], script_kernel=False)
        a, b = {"verin_commit": "A"}, {"verin_commit": "B"}

        def measure(_name, size, *_args):
            if size == 80:
                bench.retry_points(second, "second", b)
            return {"n": size, "check": True}

        with TemporaryDirectory() as directory, patch.object(bench, "STORE", Path(directory) / "results.json"):
            with patch.object(bench, "run_size", side_effect=measure):
                bench.retry_points(first, "first", a)
            store = bench.load_store()
        self.assertEqual(store["runs"], {"first": a, "second": b})
        self.assertEqual([(r["n"], r["run"]) for r in store["sweeps"]["expand_dense"]["rows"]],
                         [(40, "first"), (60, "second"), (80, "first")])

    def test_ranking_uses_instructions_and_excludes_uncounted_or_unchecked_answers(self):
        def case(ci, mi, ct, mt, check=True):
            return {"check": check, "verin": {"instructions": ci, "seconds": ct},
                    "mathematica": {"instructions": mi, "seconds": mt}}

        ranked = ranked_gaps({"workloads": {
            "more-instructions": dict(case(18, 3, .001, .002), run="recheck", mathematica_run="original"),
            "more-wall-time": case(10, 3, .003, .001),
            "unchecked": case(100, 3, .001, .002, check=False),
            "uncounted": case(18, 0, .001, .002),
        }}).splitlines()[2:]
        self.assertEqual(len(ranked), 2)
        self.assertIn("`more-instructions` | 1 | 2 | 6× | `recheck` | `original`", ranked[0])
        self.assertIn("`more-wall-time` | 3 | 1 | 3.333×", ranked[1])

    def test_limit_answer_preserves_infinities_and_exact_constants(self):
        code = check_code("limit_values", "-∞; -exp(2); ℯ; ∞")
        self.assertIn("{-Infinity, -Exp[2], E, Infinity}", code)

    def test_series_answer_preserves_the_order_for_the_comparison(self):
        code = check_code("series_value", "a^(2/5) - 2·a³/3 + O(a⁴)")
        self.assertIn("a^(2/5)-2*a^(3)/3", code)
        self.assertIn("r[[5]]/r[[6]] == (4)", code)
        self.assertIn("did not report the series order", check_code("series_value", "a"))


    def test_matrix_comparison_refuses_to_discard_a_non_determinant_guard(self):
        for kind in ("matrix_inverse", "matrix_linear_solve"):
            with self.subTest(kind=kind):
                self.assertEqual(check_code(kind, "matrix((1,),)  (x > 0)"),
                                 'ok = False; detail = "expected a nonzero determinant condition";')

    def test_polynomial_solve_sweep_refuses_unchecked_conditions(self):
        for result in ('{"matrix": "matrix((1,),)", "nonzeros": []}',
                       '{"matrix": "matrix((1,),)", "nonzeros": [null]}'):
            with self.subTest(result=result):
                self.assertEqual(
                    sweep_check_code("exact_polynomial_linear_solve", {}, {"result": result}),
                    'ok = Missing["untranslated"]; detail = "expected one nonzero determinant condition";',
                )

    def test_span_checks_keep_single_vectors_in_a_basis_list(self):
        for source, wolfram in (("Vector(1, 2)", "List[1,2]"),
                                ("matrix((1,), (2,))", "List[{1},{2}]")):
            for kind in ("null_space", "row_space", "column_space"):
                with (self.subTest(kind=kind, source=source),
                      patch("mathematica_workload_run.to_code", return_value=[source])):
                    check = check_code(kind, source)
                    self.assertIn(f'ToExpression["{{{wolfram}}}"]', check)
                    self.assertIn("MatrixRank[cv]", check)

    def test_local_data_preserves_dependent_coordinates_and_exact_literals(self):
        source = "MutableDenseMatrix([[Add(Rational(-2, 3), Function('u5')(Symbol('t')))]])"
        self.assertEqual(encode(source, coordinates=True), "Identity[{{Plus[Rational[-2,3],x11]}}]")
        with self.assertRaises(ValueError):
            encode(source)

    def test_tex_printer_check_decodes_matrix_shape_and_exponents(self):
        self.assertEqual(_printed_tex(r"\begin{pmatrix} 1 & x \\ x & x^{2} \end{pmatrix}"),
                         "{{1,x},{x,x^(2)}}")
        with self.assertRaises(ValueError):
            _printed_tex(r"x^{y}")

    def test_timing_summary_carries_repeated_wall_range_even_when_instruction_counts_match(self):
        from mathematica_workload_run import _summary

        samples = [{"seconds": seconds, "instructions": 42} for seconds in (.005, .001, .002)]
        for summary in (_summary(samples), bench.side_summary(samples, "seconds")):
            self.assertEqual(summary["seconds"], .002)
            self.assertEqual(summary["wall_range"], [.001, .005])

    def test_wall_ranking_orders_workloads_and_sweeps_by_confirmed_elapsed_loss(self):
        from mathematica_report import wall_gaps

        def case(vt, mt, vr, mr, vi=10, mi=100):
            return {"check": True, "verin": {"seconds": vt, "wall_range": vr, "instructions": vi},
                    "mathematica": {"seconds": mt, "wall_range": mr, "instructions": mi}}

        a = case(.080, .020, [.075, .085], [.018, .021])
        b = case(.003, .001, [.0029, .0031], [.0009, .0011], 1000, 10)
        text = wall_gaps({"workloads": {
            "clock-rank": a, "same-program": a,
            "overlap": case(.03, .02, [.019, .032], [.018, .026]),
            "below-resolution": case(.000002, .000001, [.000002, .000002], [.000001, .000001]),
            "faster": case(.01, .02, [.009, .011], [.019, .022]),
            "wrong-answer": {**a, "check": False},
            "single-timing": case(.003, .002, None, None),
            "single-timing-faster": case(.001, .002, None, None),
        }, "sweeps": {"sweep": {"rows": [{**b, "n": 4}]}}})
        self.assertIn("| 1 | `clock-rank` | 80.0000 | 20.0000 | 60.0000 | 0.1× |", text)
        self.assertIn("| 2 | `same-program` |", text)
        self.assertIn("| 3 | `sweep[4]` | 3.0000 | 1.0000 | 2.0000 | 100× |", text)
        self.assertIn("1 not slower; 2 positive gaps within noise; 3 unrankable", text)
        self.assertIn("| `single-timing` | no repeated wall times |", text)
        self.assertIn("| `wrong-answer` | no checked result |", text)
