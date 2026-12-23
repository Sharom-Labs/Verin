"""Ranking answer quality must not reward a worse or unverified answer."""

from contextlib import nullcontext
import hashlib
import json
import sys
import unittest
from math import cos, sin, sqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from mathematica_simplify import MissingProbeVariable, check, rankings, report, save
from mathematica_simplify_ladders import ladder_cases
from mathematica_sweeps import SWEEPS
import simplify_frontier as frontier


def case(name, verin_leaves, verin_ms, *, status="value-equal", hole=False):
    return {
        "id": name,
        "pairing": "search/FullSimplify",
        "check": {"status": status, "sizes": [20, 5, verin_leaves],
                  "probes": [[False, False, False, hole]]},
        "verin": {"wall_nanoseconds": [verin_ms * 1_000_000]},
        "mathematica": {"samples": [{"seconds": .002, "aborted": False}]},
    }


class SimplifyProbeTests(unittest.TestCase):
    def test_unbound_probe_symbols_fail_with_case_and_point(self):
        session = Mock()
        session.run.return_value = [{"missing_probe_variables": [[], ["b", "f"], []]}]
        fixture = {"id": "unbound-wave", "expression": "f(b) - f(b)", "reference": "0"}
        native = {"simplify": {"complete": True, "value": "0", "conditions": []}}
        with self.assertRaisesRegex(MissingProbeVariable, r"unbound-wave.*probe 2: b, f"):
            check(session, fixture, {"result": "0"}, native)


class FrontierAuditTests(unittest.TestCase):
    def test_unfinished_audit_is_retryable_without_a_size_verdict(self):
        case = {'id': 'constant', 'wolfram': '3', 'domains': {}, 'functions': {}}
        native = {'simplify': {'value': 'Integer(3)', 'complete': True, 'conditions': []}}
        for error, expected in [('kernel timeout', 'audit-timeout'),
                                ('kernel suspended', 'audit-error')]:
            with self.subTest(error=error):
                session = SimpleNamespace(run=lambda *_args, **_kwargs: [{'error': error, 'diagnostic': ''}])
                record = frontier.audit(session, case, native, is_native=True)
                self.assertEqual(record['status'], expected)
                self.assertEqual(record['error'], error)
                self.assertNotIn('size', record)

    def test_report_displays_censored_time_without_a_size_verdict(self):
        row = {'id': 'rational', 'families': ['rational'],
               'verin': {'wall_nanoseconds': [1000], 'audit': {'status': 'value-equal', 'size': 1}},
               'Simplify': {'sample': {'seconds': .002, 'aborted': False},
                            'audit': {'status': 'value-equal', 'size': 2}},
               'FullSimplify': {'sample': {'seconds': 4.5, 'aborted': True},
                                'audit': {'status': 'timeout'}}}
        frontier.compare_sizes(row)
        self.assertIn('| rational | 0.001 / value-equal | 2.000 / value-equal | 4500.000 / timeout | -1 / — |',
                      frontier.report([row]))

    def test_measured_leaves_do_not_score_a_wrong_answer_or_an_empty_domain(self):
        row = {'id': 'scalar', 'families': ['rational'],
               'verin': {'audit': {'status': 'wrong-value', 'size': 1, 'witness': 'x = 2'}},
               'Simplify': {'audit': {'status': 'value-equal', 'size': 2}},
               'FullSimplify': {'audit': {'status': 'value-equal', 'size': 3}}}
        frontier.compare_sizes(row)
        self.assertEqual(row['verin']['audit']['size'], 1)
        self.assertTrue(all(row[mode]['verin_size'] == 'unmeasured' for mode in frontier.MODES))
        report = frontier.report([row])
        self.assertLess(report.index('wrong-value at x = 2'), report.index('## Family ranking'))
        self.assertIn('| scalar | — / wrong-value | — / value-equal | — / value-equal | — / — |', report)

        # Older recordings may have a numeric delta even when no common
        # defined value was measured. Keep those timings, not the verdict.
        row['verin']['audit']['status'] = 'empty-domain'
        row['Simplify']['size_delta'] = -1
        self.assertIn('| scalar | — / empty-domain | — / value-equal | — / value-equal | — / — |',
                      frontier.report([row]))

    def test_family_priority_keeps_witnessed_domain_extensions_out_of_excess(self):
        def row(id, family, deltas, verdict='value-equal', *, verin_verdict='value-equal'):
            record = {'id': id, 'families': [family],
                      'verin': {'audit': {'status': verin_verdict, 'size': 100}}}
            for mode, delta in zip(frontier.MODES, deltas, strict=True):
                record[mode] = {'audit': {'status': verdict, 'value_evidence': 'value-equal',
                                          'size': 100 - delta}}
            frontier.compare_sizes(record)
            return record

        result = frontier.report([
            row('laurent', 'rational', (8, 11)),
            row('quotient', 'rational', (-9, -2)),
            row('periodic', 'trigonometric', (1, 2)),
            row('removable-pole', 'trigonometric', (50, 51), 'extended-domain'),
            row('unresolved', 'trigonometric', (75, 76), verin_verdict='unverified'),
        ])
        # The extensions stay in the size counts; neither those nor the
        # unverified answer can jump ahead of a larger usable excess.
        rational = '| rational | 2 | 1 / 0 / 1 | 1 / 0 / 1 | 8 | 11 |'
        trig = '| trigonometric | 3 | 2 / 0 / 0 | 2 / 0 / 0 | 1 | 2 |'
        self.assertLess(result.index(rational), result.index(trig))

    def test_interrupted_retry_does_not_erase_a_measured_timeout(self):
        fixture = dict(id='scalar', origin='stored-tests', source='test_simplify',
                       expression='x', domains={'x': 'Complexes'}, families=['rational'])
        native = {'simplify': {'value': 'x'}, 'wall_nanoseconds': [1000]}
        old = {'verin': native | {'audit': {'status': 'value-equal'}},
               'Simplify': {'result': 'x', 'sample': {'seconds': .001, 'aborted': False},
                            'audit': {'status': 'value-equal'}},
               'FullSimplify': {'result': '$Aborted', 'sample': {'seconds': 4.5, 'aborted': True},
                                'audit': {'status': 'timeout'}}}
        with (patch.object(frontier, 'native', return_value=native),
              patch.object(frontier, 'boot', side_effect=frontier.KernelUnavailable('startup interrupted'))):
            row = frontier.measure_case(object(), fixture, None, 0, old)
        self.assertEqual(row['FullSimplify'], old['FullSimplify'] | {'last_retry_error': 'startup interrupted'})

    def test_reaudit_keeps_each_saved_result_and_time(self):
        # Updating correctness evidence must not relabel the same run as a
        # fresh timing, or change which engine/version produced an answer.
        fixture = dict(id='rational-square', origin='stored-tests', source='test_simplify',
                       expression='(x+y)**2/(x+y)', domains={'x': 'Complexes', 'y': 'Complexes'},
                       families=['rational'])
        old = {'version': 'measurement version',
               'verin': {'simplify': {'value': 'x+y', 'conditions': ['(x+y).not_equal_to(0)']},
                         'wall_nanoseconds': [700], 'audit': {'status': 'audit-error'}},
               'Simplify': {'result': 'x + y', 'sample': {'seconds': .003},
                            'audit': {'status': 'audit-error'}},
               'FullSimplify': {'result': 'y + x', 'sample': {'seconds': .005},
                                'audit': {'status': 'audit-error'}}}
        with (patch.object(frontier, 'boot', return_value='audit version'),
              patch.object(frontier, 'audit', return_value={'status': 'value-equal', 'size': 3})):
            row = frontier.measure_case(object(), fixture, None, 0, old, reaudit=True)
        self.assertEqual(row['version'], 'measurement version')
        self.assertEqual(row['audit_version'], 'audit version')
        for name in ('verin', 'Simplify', 'FullSimplify'):
            self.assertEqual(row[name], old[name] | {'audit': {'status': 'value-equal', 'size': 3}})
            self.assertEqual(old[name]['audit'], {'status': 'audit-error'})

    def test_new_auditor_rechecks_reused_measurements_without_retiming_wolfram(self):
        fixture = dict(id='rational-square', origin='stored-tests', source='test_simplify',
                       expression='(x+y)**2/(x+y)', domains={'x': 'Complexes', 'y': 'Complexes'},
                       families=['rational'])
        saved_audit = {'status': 'sampled'}
        measurement = {'result': 'x + y', 'sample': {'seconds': .003, 'aborted': False}}
        simplify = {'value': 'x+y'}
        old = {'version': 'measurement version',
               'verin': {'simplify': simplify, 'wall_nanoseconds': [800], 'audit': saved_audit},
               **{mode: measurement | {'audit': saved_audit} for mode in frontier.MODES}}
        new_audit = {'status': 'value-equal', 'size': 3}
        with (patch.object(frontier, 'boot', return_value='audit version'),
              patch.object(frontier, 'audit', return_value=new_audit),
              patch.object(frontier, 'native', return_value={'simplify': simplify, 'wall_nanoseconds': [725]}),
              patch.object(frontier, 'reference', side_effect=AssertionError('reference was remeasured'))):
            row = frontier.measure_case(object(), fixture, None, 0, old, reuse_audits=False)
        self.assertEqual(row['version'], 'measurement version')
        self.assertEqual(row['audit_version'], 'audit version')
        self.assertEqual(row['verin'], {'simplify': simplify, 'wall_nanoseconds': [725], 'audit': new_audit})
        for mode in frontier.MODES:
            self.assertEqual(row[mode], measurement | {'audit': new_audit})


class SimplifyRankingsTests(unittest.TestCase):
    def test_ranks_size_before_clock_and_reports_wrong_results_separately(self):
        results = rankings([
            case("two-ms-gap", 5, 4),
            case("wrong", 1, 19, status="wrong-value"),
            case("unsimplified", 20, 1),
            case("five-ms-gap", 4, 7),
            case("somewhat-larger", 7, 30),
            case("unchecked", 5, 18, status="unverified-value"),
        ])
        self.assertEqual([row["id"] for row in results["correctness"]], ["wrong"])
        self.assertEqual([row["id"] for row in results["quality"]], ["unsimplified", "somewhat-larger"])
        self.assertEqual([row["id"] for row in results["clock"]], ["five-ms-gap", "two-ms-gap"])

    def test_hole_filling_is_not_counted_as_an_equal_domain_wall_win(self):
        results = rankings([
            case("guarded-but-larger", 12, 4, hole=True),
            case("guarded-and-same-size", 5, 6, hole=True),
        ])
        self.assertEqual([row["id"] for row in results["quality"]], ["guarded-but-larger"])
        self.assertTrue(results["quality"][0]["mathematica_extended_domain"])
        self.assertEqual(results["clock"], [])

    def test_full_timing_rank_retains_noncomparable_and_negative_deltas(self):
        fast = case("fast", 5, 1)
        hole = case("hole", 6, 5, hole=True)
        slower = case("slower", 5, 4)
        missing = case("missing", 5, 2, status="mathematica-error")
        missing["mathematica"]["samples"].clear()
        passes = case("passes", 5, 99) | {"pairing": "passes/Simplify"}
        results = rankings([fast, hole, slower, missing, passes])
        self.assertEqual([(r["id"], r["delta_ms"]) for r in results["timing_rank"]["search/FullSimplify"]],
                         [("hole", 3), ("slower", 2), ("fast", -1), ("missing", None)])
        self.assertEqual([r["id"] for r in results["timing_rank"]["passes/Simplify"]], ["passes"])
        self.assertNotIn("hole", [r["id"] for r in results["clock"]])

    def test_interleaved_simplification_runs_keep_both_results_and_report(self):
        settings = dict(commit="revision", version="15", full_simplify_budget_ms=50)
        a, b, c = (case(name, 10, ms) for name, ms in (("a", 4), ("b", 6), ("c", 7)))
        first = dict(settings, requested_rows=[(r["id"], r["pairing"]) for r in (a, c)])
        second = dict(settings, requested_rows=[(b["id"], b["pairing"])])
        with TemporaryDirectory() as directory:
            output = Path(directory) / "simplify.json"
            save(output, first, a)
            save(output, second, b)
            save(output, first, c)
            result = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual({r["id"] for r in result["rows"]}, {"a", "b", "c"})
            self.assertIn("Compared 3 of 3 requested pairings", output.with_suffix(".md").read_text(encoding="utf-8"))
            with self.assertRaisesRegex(ValueError, "different comparison settings"):
                save(output, dict(second, commit="other-revision"), b)
            self.assertEqual(json.loads(output.read_text(encoding="utf-8")), result)


class SimplifyLadderTests(unittest.TestCase):
    def test_generated_rungs_have_the_independent_reference_values(self):
        scope = {"__builtins__": {}, "sqrt": sqrt, "sin": sin, "cos": cos, "x": 0.28}
        for case in ladder_cases(["surd-square", "shifted-double-angles"], [1, 3, 7]):
            with self.subTest(rung=case["id"]):
                self.assertAlmostEqual(eval(case["expression"], scope), eval(case["reference"], scope))

    def test_shared_sweeps_submit_the_calibrated_search_problems(self):
        scope = {"__builtins__": {}, "sqrt": sqrt, "sin": sin, "cos": cos, "x": 0.28}
        for name, width, expected in (
            ("simplify_surd_square", 6, sum(sqrt(p) for p in (2, 3, 5, 7, 11, 13))),
            ("simplify_shifted_double_angles", 224, 448),
        ):
            with self.subTest(name=name):
                build, sizes, _ = SWEEPS[name]
                self.assertIn(width, sizes)
                request = build(width)["verin"]
                self.assertEqual(request["operation"], "simplify")
                self.assertEqual(request["strategy"], "search")
                self.assertEqual(request["budget_ms"], 4000)
                expression, = request["expressions"]
                self.assertAlmostEqual(eval(expression, scope), expected)

    def test_timing_table_includes_a_rung_that_does_not_rank_as_a_gap(self):
        row = case("ladder-surd-square-6", 5, 1) | {"family": "surd-square", "size": 6}
        metadata = dict(commit="example", version="example", full_simplify_budget_ms=4000, expected_rows=1)
        self.assertFalse(rankings([row])["clock"])
        self.assertIn("| surd-square | 6 | search/FullSimplify | 20 | value-equal | 1.0000 | 2.0000 |",
                      report(metadata, [row]))


class RealSimplifyComparisons(unittest.TestCase):
    def test_censored_and_different_domain_pairs_do_not_rank_as_same_domain(self):
        from mathematica_real_simplify import ranking

        def timed(ms, domain):
            return {
                'verin': {'wall_nanoseconds': [ms * 1_000_000]},
                'mathematica': {'samples': [{'seconds': .002, 'aborted': False}]},
                'audit': {'domain': domain},
            }

        groups = ranking({'checked': timed(5, 'same'), 'probe-only': timed(8, 'no sampled difference'),
                          'filled-hole': timed(12, 'differs from source'), 'capped': timed(9800, 'same')})
        self.assertEqual([r['key'] for r in groups['same domain']], ['checked'])
        self.assertEqual([r['key'] for r in groups['no sampled difference']], ['probe-only'])
        self.assertEqual([r['key'] for r in groups['not comparable']], ['capped', 'filled-hole'])
        self.assertTrue(groups['not comparable'][0]['capped'])

    def test_one_budget_limited_repetition_disqualifies_a_pair(self):
        from mathematica_real_simplify import ranking

        pair = {'verin': {'wall_nanoseconds': [1, 2, 9_800_000_000]},
                'mathematica': {'samples': [{'seconds': .002, 'aborted': False}]},
                'audit': {'domain': 'same'}}
        pairs = {'native-capped': pair,
                 'wolfram-warmup-aborted': pair | {'verin': {'wall_nanoseconds': [1, 2, 3]},
                                                        'mathematica': {'result': '$Aborted', 'samples': []}}}
        groups = ranking(pairs)
        self.assertFalse(groups['same domain'])
        rows = {r['key']: r for r in groups['not comparable']}
        self.assertTrue(rows['native-capped']['capped'])
        self.assertTrue(rows['wolfram-warmup-aborted']['mathematica_capped'])

    def test_refresh_audit_preserves_existing_timings_under_the_same_cap(self):
        from mathematica_real_simplify import measure

        with TemporaryDirectory() as directory:
            path = Path(directory)
            fixture, output = path / 'fixture.json', path / 'output.json'
            fixture.write_text(json.dumps({'cases': [{'id': 'closed', 'strategy': 'search'}]}))
            row = {'mathematica': {'samples': [{'seconds': .25, 'aborted': False}]},
                   'verin': {'wall_nanoseconds': [50_000]}, 'audit': {'domain': 'unverified'}}
            output.write_text(json.dumps({'fixture': hashlib.sha256(fixture.read_bytes()).hexdigest(),
                                          'seconds': 30, 'revisions': {'old': {'closed/search': row}}}))
            options = SimpleNamespace(output=output, revision='old', mathematica_from=None,
                                      repeats=3, only=[], load=8, script_kernel=False,
                                      refresh_audit=True, retry_errors=False)
            with (patch('mathematica_real_simplify.FIXTURE', fixture),
                  patch('mathematica_real_simplify.kernel.measurement', return_value=nullcontext()),
                  patch('mathematica_real_simplify.audit', return_value={'domain': 'same'}),
                  patch('mathematica_real_simplify.verin.run', side_effect=AssertionError('unexpected new timing'))):
                measure(options)
            recorded = json.loads(output.read_text())
            self.assertGreater(recorded['seconds'], 30)
            audited = row | {'audit': {'domain': 'same'}}
            self.assertEqual(recorded['revisions']['old']['closed/search'], audited)

            # A failed refresh is evidence of a transport problem, not a
            # reason to discard an already established comparison.
            with (patch('mathematica_real_simplify.FIXTURE', fixture),
                  patch('mathematica_real_simplify.kernel.measurement', return_value=nullcontext()),
                  patch('mathematica_real_simplify.audit', return_value={'error': 'kernel exited'})):
                measure(options)
            self.assertEqual(json.loads(output.read_text())['revisions']['old']['closed/search'],
                             audited | {'audit_refresh_error': 'kernel exited'})


if __name__ == "__main__":
    unittest.main()
