"""The offline report never labels an unchecked CAS result as a speed win."""

import sys
import unittest
from types import SimpleNamespace
from unittest.mock import patch
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import bench_mathematica as bench
from mathematica_checks import _solution_code
from mathematica_local_data import encode
from mathematica_report import ranked_gaps, report
from mathematica_verin import to_wolfram
from mathematica_workloads import translate
from mathematica_workload_run import _printed_tex, check_code


class ComparisonTests(unittest.TestCase):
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

    def test_exact_solution_tuples_translate_indexed_roots_and_keep_their_indices(self):
        source = ('FiniteSet(Tuple(Expression.parse("root((t ↦ t⁵ − 2·t − 1), 4)"), '
                  '1 + Expression.parse("root((t ↦ t⁵ − 2·t − 1), 0)")))')
        self.assertEqual(_solution_code(source),
                         'List[List[verinIndexedRoot[verinRootVariable^5-2*verinRootVariable-1,4],'
                         '1+verinIndexedRoot[verinRootVariable^5-2*verinRootVariable-1,0]]]')
        with self.assertRaises(ValueError):
            _solution_code('FiniteSet(Tuple(Expression.parse("unsupported(x)")))')

    def test_retry_replaces_only_the_requested_size(self):
        point = bench.sweep_point("expand_dense:60")
        older = {"n": 40, "check": True, "run": "old-run"}
        store = {"sweeps": {"expand_dense": {"title": "Expand", "rows": [
            older, {"n": 60, "check": False, "run": "old-run"},
        ]}}}
        fresh = {"n": 60, "check": True}
        with patch.object(bench, "run_size", return_value=fresh), patch.object(bench, "save_store"):
            bench.retry_points(SimpleNamespace(point=[point]), store, "retry")
        self.assertEqual(store["sweeps"]["expand_dense"]["rows"], [
            older, {"n": 60, "check": True, "run": "retry"},
        ])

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
