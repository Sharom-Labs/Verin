"""The comparison uses checked observations, never invents pairs or reruns them."""

from contextlib import nullcontext
import math
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from mathematica_scaling import fit, report, sized, target
from mathematica_scaling_run import Budget, next_action, measure
from bench_mathematica import side_summary


def point(n, m, v=None):
    return {'n': n, 'check': v is not None, 'mathematica': {'seconds': m},
            'verin': {'seconds': v} if v is not None else {}}


class Scaling(unittest.TestCase):
    def test_faster_today_but_steeper_has_a_future_crossover(self):
        rows = [point(n, n**2, n**3 / 100) for n in (2, 4, 8, 16)]
        rows += [point(32, 1)]  # unchecked, so not a paired fit point
        wall = fit(rows, 'seconds')
        self.assertEqual(wall.sizes, (4, 8, 16))
        self.assertAlmostEqual(wall.verin, 3)
        self.assertAlmostEqual(wall.mathematica, 2)
        self.assertAlmostEqual(math.exp(wall.log_crossing), 100)
        self.assertIsNone(fit(rows, 'instructions'))
        text = report({'sweeps': {'family': {'rows': rows}}})
        self.assertIn('steeper; future crossover', text)
        self.assertIn('insufficient data', text)

    def test_stored_pair_is_reused(self):
        self.assertEqual(next_action([point(30, 0.96, 0.1)], [20, 30, 45]),
                         (None, 'reused stored result'))
        self.assertEqual(next_action([point(30, 0.96)], [20, 30, 45]),
                         (30, 'reuse Mathematica timing'))

    def test_uses_an_existing_point_in_the_target_band(self):
        rows = [point(20, 0.74, 0.4), point(30, 1.45, 0.8)]
        self.assertEqual(next_action(rows, [20, 30]), (None, 'reused stored result'))

    def test_new_size_from_a_mathematica_bracket_respects_stride(self):
        n, reason = target([point(12, 0.25), point(36, 2.25)], [12, 36, 54])
        self.assertEqual((n, reason), (24, 'interpolate'))
        self.assertEqual(target([point(4, 0.25), point(10, 2.25)], [4, 10]),
                         (8, 'interpolate'))

    def test_pairs_a_stored_smaller_observation_when_the_slope_is_missing(self):
        rows = [point(10, .04, .03), point(20, .29), point(30, .96, .65)]
        self.assertEqual(next_action(rows, [10, 20, 30]), (20, 'reuse Mathematica timing for slope'))

    def test_fits_use_nearby_sizes_even_when_small_pairs_already_exist(self):
        rows = [point(4, 0.01, 0.02), point(8, 0.02, 0.03),
                point(20, 0.5), point(30, 1.1, 0.8)]
        self.assertEqual(next_action(rows, [4, 8, 20, 30], fill=True),
                         (20, 'reuse Mathematica timing for slope'))

    def test_fills_lower_rungs_without_retiming_a_checked_anchor(self):
        rows = [point(30, 0.96, 0.65)]
        self.assertEqual(next_action(rows, [10, 20, 30, 40], fill=True),
                         (20, 'measure a lower size for slope'))
        self.assertTrue(sized('limit_radical_sum'))
        self.assertFalse(sized('limit_gruntz'))

    def test_capped_probe_is_not_used_as_a_timing_or_retried(self):
        capped = {'n': 144, 'mathematica_error': 'kernel timeout'}
        n, reason = target([point(96, 0.3), capped], [64, 96, 144, 216])
        self.assertEqual((n, reason), (120, 'bisect below capped probe'))

    def test_historical_timing_beyond_cap_is_not_fit_as_a_completed_run(self):
        rows = [point(10, .04, 1), point(20, .29, 3), point(30, .96, 25)]
        store = {'sweeps': {'family': {'rows': rows}},
                 'scaling_passes': {'pass': {'seconds': 0, 'cap_seconds': 3600, 'families': {}}}}
        text = report(store)
        self.assertIn('>10 s (historical)', text)
        self.assertNotIn('10, 20, 30', text)
        self.assertEqual(next_action(rows, [10, 20, 30]), (30, 'reuse Mathematica timing'))

    def test_report_shows_families_the_budget_did_not_reach(self):
        store = {'scaling_passes': {'pass': {'seconds': 3600, 'cap_seconds': 3600,
                                            'families': {'family': 'not visited'}}}}
        self.assertIn('| `family` | — | — | — | wall | — | — | — | — | insufficient data |', report(store))

    def test_budget_bounds_each_call_and_excludes_queue_time(self):
        with (patch('mathematica_scaling_run.kernel.measurement', return_value=nullcontext()),
              patch('mathematica_scaling_run.time.monotonic', side_effect=[100, 100, 107, 200, 200, 205])):
            b = Budget(12, 8)
            with b.sample() as deadline:
                self.assertEqual(deadline, 110)
            with b.sample() as deadline:
                self.assertEqual(deadline, 205)
            with b.sample() as deadline:
                self.assertIsNone(deadline)
            self.assertEqual(b.used, 12)

    def test_two_sides_of_a_pair_get_separate_caps_without_unlocking(self):
        with (patch('mathematica_scaling_run.kernel.measurement', return_value=nullcontext()) as lock,
              patch('mathematica_scaling_run.time.monotonic', side_effect=[100, 100, 106, 112])):
            b = Budget(14, 8, allow_gates=True)
            with b.group() as deadline:
                self.assertEqual(deadline(), (110, True))
                self.assertEqual(deadline(), (114, False))
            lock.assert_called_once_with(8, allow_gates=True)
            self.assertEqual(b.used, 12)

    def test_verin_timeout_keeps_the_mathematica_point(self):
        class Session:
            def run(self, code, timeout, *, deadline):
                return [{'samples': [{'seconds': 1.1, 'instructions': 7, 'aborted': False}]}]

        item = dict(setup='', body='1', verin={})
        with (patch('mathematica_scaling_run.kernel.measurement', return_value=nullcontext()),
              patch('mathematica_scaling_run.verin.run', return_value={'error': 'timeout after 10 s'}) as run):
            row = measure(20, item, None, Session(), Budget(60, 8), side_summary=side_summary)
        self.assertGreater(run.call_args.kwargs['timeout'], 0)
        self.assertLessEqual(run.call_args.kwargs['timeout'], 10)
        self.assertEqual(row['scaling_verin_timeout'], 10)
        self.assertEqual(row['mathematica']['seconds'], 1.1)
        self.assertFalse(row['check'])
