"""The nightly won't overwrite local work or mistake a failed step for a pass."""

import os
import subprocess
import sys
import unittest
from datetime import datetime, timezone
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from nightly import environment, prepare, report, run_step


class NightlyTests(unittest.TestCase):
    def setUp(self):
        self.directory = Path(self.enterContext(TemporaryDirectory(prefix="verin nightly "))).resolve()

    def test_nightly_does_not_share_build_or_verdict_caches(self):
        from unittest.mock import patch

        with patch.dict(os.environ, {"GOVERNOR_EXEMPT": "1", "CARGO_TARGET_DIR": "other-target",
                                     "LAKE_ARTIFACT_CACHE": "true", "LAKE_CACHE_DIR": "shared"}):
            env = environment(self.directory)
        self.assertNotIn("GOVERNOR_EXEMPT", env)
        self.assertEqual(env["CARGO_TARGET_DIR"], str(self.directory / "target"))
        self.assertEqual(env["LAKE_ARTIFACT_CACHE"], "false")
        self.assertEqual(env["LAKE_CACHE_DIR"], "")
        self.assertEqual(env["VERIN_LEAN_PROJECT"], str(self.directory / "lean"))

    def test_refuses_to_overwrite_a_dirty_detached_worktree(self):
        root = self.directory / "source"
        root.mkdir()
        worktree = self.directory / "lean-check-nightly"

        def git(*args):
            return subprocess.check_output(["git", *args], text=True, cwd=root).strip()

        git("init", "-q", "-b", "main")
        git("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-qm", "base", "--allow-empty")
        git("worktree", "add", "-q", "--detach", str(worktree), "main")
        stray = worktree / "uncommitted.txt"
        stray.write_text("preserve me", encoding="utf-8")
        with self.assertRaisesRegex(RuntimeError, "uncommitted.txt"):
            prepare(root, worktree, self.directory / "packages", git("rev-parse", "main"), dict(os.environ))
        self.assertEqual(stray.read_text(encoding="utf-8"), "preserve me")

    def test_step_failure_is_written_to_both_reports(self):
        steps = []
        path = self.directory
        self.assertFalse(run_step(steps, "failed-check", [sys.executable, "-c", "raise SystemExit(5)"],
                                  path, dict(os.environ), path, pytest_report=path / "missing.xml"))
        self.assertTrue(run_step(steps, "independent-check", [sys.executable, "-c", "pass"],
                                 path, dict(os.environ), path))
        date = datetime(2025, 5, 1, tzinfo=timezone.utc)
        self.assertFalse(report(path, date, "123abc", steps))
        latest = (path / "latest.md").read_text(encoding="utf-8")
        self.assertEqual(latest, (path / "2025-05-01.md").read_text(encoding="utf-8"))
        for value in ("`123abc`", "| failed-check | FAIL |", "| independent-check | PASS |"):
            self.assertIn(value, latest)

    def test_empty_pytest_selection_is_reported_explicitly(self):
        steps = []
        path = self.directory
        xml = path / "empty.xml"
        xml.write_text('<testsuites><testsuite tests="0" errors="0" failures="0" /></testsuites>', encoding="utf-8")
        self.assertTrue(run_step(steps, "python-slow", [sys.executable, "-c", "raise SystemExit(5)"],
                                 path, dict(os.environ), path, pytest_report=xml))
        self.assertIn("No Python tests marked slow", steps[0].detail)
