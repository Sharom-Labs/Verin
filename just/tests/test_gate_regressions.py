"""A passing gate still shows the instruction regressions the test runner flagged."""

import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import gate  # noqa: E402


def finding(kind: str, description: str) -> dict:
    return {"kind": kind, "description": description}


class FlaggedRegressions(unittest.TestCase):
    def report(self, directory: Path, tests: list[dict]) -> Path:
        path = directory / "report.json"
        path.write_text(json.dumps({"tests": tests}))
        return path

    def test_only_non_failing_instruction_regressions_are_listed(self):
        directory = Path(self.enterContext(TemporaryDirectory()))
        path = self.report(directory, [
            {"id": "a/a::grew", "fails": False,
             "findings": [finding("instruction_regression", "instructions 100 -> 164 (+64.0%)")]},
            {"id": "a/a::failed", "fails": True,
             "findings": [finding("instruction_regression", "instructions 1 -> 9 (+800.0%)")]},
            {"id": "a/a::other", "fails": False,
             "findings": [finding("contended", "1.9x slower"), finding("unmeasured", "no guard")]},
        ])
        self.assertEqual(
            gate.flagged_regressions(path, since=0.0),
            ["a/a::grew: instructions 100 -> 164 (+64.0%)"],
        )

    def test_a_report_older_than_the_gate_is_ignored(self):
        directory = Path(self.enterContext(TemporaryDirectory()))
        path = self.report(directory, [
            {"id": "a/a::grew", "fails": False,
             "findings": [finding("instruction_regression", "instructions 100 -> 164 (+64.0%)")]},
        ])
        old = time.time() - 3600
        os.utime(path, (old, old))
        self.assertEqual(gate.flagged_regressions(path, since=time.time()), [])

    def test_a_missing_or_unreadable_report_lists_nothing(self):
        directory = Path(self.enterContext(TemporaryDirectory()))
        self.assertEqual(gate.flagged_regressions(directory / "absent.json", since=0.0), [])
        (directory / "bad.json").write_text("{")
        self.assertEqual(gate.flagged_regressions(directory / "bad.json", since=0.0), [])


class LandingPolicy(unittest.TestCase):
    def command_for(self, onto, accept=None):
        listed = gate.steps(2, None, Path("report.json"), onto, False, accept)
        return next(command for name, command, _ in listed if name == "test")

    def test_a_landing_on_main_fails_on_regressions(self):
        self.assertIn("--fail-on-regression", self.command_for("main"))

    def test_an_accepted_regression_only_flags(self):
        self.assertNotIn("--fail-on-regression", self.command_for("main", "small inputs pay for the band split"))

    def test_other_branches_only_flag(self):
        self.assertNotIn("--fail-on-regression", self.command_for("lane-x"))
        self.assertNotIn("--fail-on-regression", self.command_for(None))

    def test_a_failing_regression_is_recognized(self):
        directory = Path(self.enterContext(TemporaryDirectory()))
        path = directory / "report.json"
        path.write_text(json.dumps({"tests": [
            {"id": "a/a::grew", "fails": True,
             "findings": [finding("instruction_regression", "instructions 100 -> 164 (+64.0%)")]},
        ]}))
        self.assertTrue(gate.failing_regressions(path, since=0.0))
        path.write_text(json.dumps({"tests": [
            {"id": "a/a::slow", "fails": True, "findings": [finding("over_budget", "2.1 ms")]},
        ]}))
        self.assertFalse(gate.failing_regressions(path, since=0.0))


if __name__ == "__main__":
    unittest.main()


class BaselineSnapshot(unittest.TestCase):
    def test_restore_returns_the_files_to_the_snapshot(self):
        import tempfile
        with tempfile.TemporaryDirectory() as root:
            directory = gate.Path(root) / "baselines"
            directory.mkdir()
            (directory / "machine.json").write_text('{"a": 1}')
            kept = gate.snapshot_baselines(directory)
            (directory / "machine.json").write_text('{"a": 2}')
            (directory / "other.json").write_text("{}")
            gate.restore_baselines(directory, kept)
            self.assertEqual((directory / "machine.json").read_text(), '{"a": 1}')
            self.assertFalse((directory / "other.json").exists())

    def test_missing_directory_snapshots_empty(self):
        import tempfile
        with tempfile.TemporaryDirectory() as root:
            self.assertEqual(gate.snapshot_baselines(gate.Path(root) / "absent"), {})
