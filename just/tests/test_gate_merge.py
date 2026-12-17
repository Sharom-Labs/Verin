"""Exercise merge-gate startup in an isolated repository."""

import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

DRIVER = Path(__file__).resolve().parents[1]


class MergeGate(unittest.TestCase):
    def test_the_merge_runs_the_candidates_checks(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        self.git(root, "init", "-q", "-b", "base")
        self.git(root, "config", "user.name", "Gate test")
        self.git(root, "config", "user.email", "gate-test@example.invalid")
        (root / "just").mkdir()
        for module in ("extract_cache.py", "machine_lock.py"):
            shutil.copyfile(DRIVER / module, root / "just" / module)
        self.write_driver(root, "old-check", 1)
        self.git(root, "add", "just")
        self.git(root, "commit", "-qm", "Base")
        self.git(root, "switch", "-qc", "candidate")
        self.write_driver(root, "new-check", 0)
        self.git(root, "commit", "-qam", "Candidate changes the check")
        candidate = self.git(root, "rev-parse", "HEAD")
        self.git(root, "switch", "-q", "base")
        (root / "readme.txt").write_text("Base-only documentation\n", encoding="utf-8")
        self.git(root, "add", "readme.txt")
        self.git(root, "commit", "-qm", "Base documentation")

        self.gate(root)
        self.assertEqual(self.git(root, "branch", "--show-current"), "base")
        self.assertEqual(self.git(root, "rev-parse", "HEAD^2"), candidate)
        logs = list((root / ".git" / "cedar-gate-history").glob("*.jsonl"))
        self.assertEqual(len(logs), 1)
        run = json.loads(logs[0].read_text(encoding="utf-8"))
        self.assertEqual([step["name"] for step in run["steps"]], ["merge", "new-check"])
        self.assertTrue(run["landed"])

        # An already-merged candidate still runs the checks and leaves the
        # base checked out, even though the merge did not advance HEAD.
        landed = self.git(root, "rev-parse", "HEAD")
        self.gate(root)
        self.assertEqual(self.git(root, "branch", "--show-current"), "base")
        self.assertEqual(self.git(root, "rev-parse", "HEAD"), landed)

    def gate(self, root):
        gate = subprocess.run(
            ["uv", "run", "--quiet", "just/gate.py", "--merge", "candidate"],
            cwd=root, capture_output=True, text=True,
            env={**os.environ, "UV_OFFLINE": "1", "PYTHONDONTWRITEBYTECODE": "1"},
        )
        self.assertEqual(gate.returncode, 0, gate.stdout + gate.stderr)

    @staticmethod
    def git(root, *args):
        return subprocess.run(
            ["git", *args], cwd=root, check=True, capture_output=True, text=True,
        ).stdout.strip()

    @staticmethod
    def write_driver(root, check, status):
        source = (DRIVER / "gate.py").read_text(encoding="utf-8")
        # Only replace the expensive checks. Merge, restart, checking the
        # candidate checkout and landing are the real gate code.
        definition = (
            "def steps(*args):\n"
            f"    return [({check!r}, [sys.executable, '-c', 'raise SystemExit({status})'], ROOT)]\n\n\n"
        )
        (root / "just" / "gate.py").write_text(
            source.replace('if __name__ == "__main__":', definition + 'if __name__ == "__main__":'),
            encoding="utf-8",
        )
