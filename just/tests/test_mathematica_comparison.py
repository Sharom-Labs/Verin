"""The offline report never labels an unchecked CAS result as a speed win."""

import sys
import unittest
from types import SimpleNamespace
from unittest.mock import patch
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import bench_mathematica as bench
from mathematica_report import report
from mathematica_verin import to_wolfram
from mathematica_workloads import translate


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
