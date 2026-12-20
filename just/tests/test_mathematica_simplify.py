"""Ranking answer quality must not reward a worse or unverified answer."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from mathematica_simplify import rankings


def case(name, verin_leaves, verin_ms, *, status="value-equal", hole=False):
    return {
        "id": name,
        "pairing": "search/FullSimplify",
        "check": {"status": status, "sizes": [20, 5, verin_leaves],
                  "probes": [[False, False, False, hole]]},
        "verin": {"wall_nanoseconds": [verin_ms * 1_000_000]},
        "mathematica": {"samples": [{"seconds": .002, "aborted": False}]},
    }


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
