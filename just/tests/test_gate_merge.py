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
        for module in ("extract_cache.py", "lean_environment.py", "machine_lock.py", "source_stamp.py"):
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

        self.gate(root, "--merge", "candidate")
        self.assertEqual(self.git(root, "branch", "--show-current"), "base")
        self.assertEqual(self.git(root, "rev-parse", "HEAD^2"), candidate)
        logs = list((root / ".git" / "cedar-gate-history").glob("*.jsonl"))
        self.assertEqual(len(logs), 1)
        run = json.loads(logs[0].read_text(encoding="utf-8"))
        self.assertEqual(
            [step["name"] for step in run["steps"]], ["merge", "new-check", "extract-arithmetic"],
        )
        self.assertTrue(run["landed"])

        # An already-merged candidate still runs the checks and leaves the
        # base checked out, even though the merge did not advance HEAD.
        landed = self.git(root, "rev-parse", "HEAD")
        self.gate(root, "--merge", "candidate")
        self.assertEqual(self.git(root, "branch", "--show-current"), "base")
        self.assertEqual(self.git(root, "rev-parse", "HEAD"), landed)

        # The pass recorded by the merge worker must also be reusable by
        # a normal gate after an unrelated edit, with the same tool PATH.
        (root / "readme.txt").write_text("Unrelated edit\n", encoding="utf-8")
        self.gate(root)
        standalone = json.loads(logs[0].read_text(encoding="utf-8").splitlines()[-1])
        self.assertEqual(standalone["steps"][-1]["name"], "extract-arithmetic")
        self.assertTrue(standalone["steps"][-1].get("skipped"), standalone)

    def test_conflicts_only_in_generated_files_are_regenerated(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        self.git(root, "init", "-q", "-b", "base")
        self.git(root, "config", "user.name", "Gate test")
        self.git(root, "config", "user.email", "gate-test@example.invalid")
        (root / "just").mkdir()
        for module in ("extract_cache.py", "lean_environment.py", "machine_lock.py", "source_stamp.py"):
            shutil.copyfile(DRIVER / module, root / "just" / module)
        self.write_driver(root, "check", 0)
        # A generator whose output has a summary line every input change
        # touches, so two independent input edits conflict in the output.
        (root / "generate.py").write_text(
            "from pathlib import Path\n"
            "lines = Path('source.txt').read_text().splitlines()\n"
            "out = Path('crates/api/src/generated/out.rs')\n"
            "out.parent.mkdir(parents=True, exist_ok=True)\n"
            "out.write_text(f'// {len(lines)} lines\\n' + ''.join(f'// {l}\\n' for l in lines))\n",
            encoding="utf-8",
        )
        (root / "justfile").write_text("generate:\n    python3 generate.py\n", encoding="utf-8")
        (root / "source.txt").write_text("a\nb\nc\nd\ne\nf\n", encoding="utf-8")
        subprocess.run(["python3", "generate.py"], cwd=root, check=True)
        self.git(root, "add", ".")
        self.git(root, "commit", "-qm", "Base")
        self.git(root, "switch", "-qc", "candidate")
        (root / "source.txt").write_text("a\nb\nc\nd\ne\nf\ng\n", encoding="utf-8")
        subprocess.run(["python3", "generate.py"], cwd=root, check=True)
        self.git(root, "commit", "-qam", "Candidate adds a line at the end")
        self.git(root, "switch", "-q", "base")
        (root / "source.txt").write_text("z\na\nb\nc\nd\ne\nf\n", encoding="utf-8")
        subprocess.run(["python3", "generate.py"], cwd=root, check=True)
        self.git(root, "commit", "-qam", "Base adds a line at the start")

        self.gate(root, "--merge", "candidate")
        self.assertEqual(self.git(root, "branch", "--show-current"), "base")
        self.assertEqual(
            (root / "crates/api/src/generated/out.rs").read_text(encoding="utf-8").splitlines()[0],
            "// 8 lines",
        )
        self.assertEqual(self.git(root, "status", "--porcelain"), "")

    def gate(self, root, *args):
        gate = subprocess.run(
            ["uv", "run", "--quiet", "just/gate.py", *args],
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
        # candidate checkout, landing and publishing/reading cache passes
        # are the real gate code. Model a fingerprint sensitive to PATH,
        # as the real cache is, without requiring Charon and Aeneas.
        stamp_code = "import os; from pathlib import Path; stamp = os.environ['VERIN_SOURCE_STAMP']; "
        write = stamp_code + f"Path('.git/test-stamp').write_text(stamp); raise SystemExit({status})"
        check_stamp = stamp_code + "assert stamp and stamp == Path('.git/test-stamp').read_text()"
        definition = (
            "class Fingerprints:\n"
            "    def __init__(self, env): self.path = env['PATH']\n"
            "    def of(self, step): return self.path\n\n"
            "def steps(*args):\n"
            f"    yield ({check!r}, [sys.executable, '-c', {write!r}], ROOT)\n"
            f"    yield ('extract-arithmetic', [sys.executable, '-c', {check_stamp!r}], ROOT)\n\n\n"
        )
        (root / "just" / "gate.py").write_text(
            source.replace('if __name__ == "__main__":', definition + 'if __name__ == "__main__":'),
            encoding="utf-8",
        )
