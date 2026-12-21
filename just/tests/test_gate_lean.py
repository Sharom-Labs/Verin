"""The gate's Lean requirement and its `--lean-build` checkout, in an
isolated repository: a change under lean/ cannot pass without the Lean
build, and the build directory must be a clean checkout."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

DRIVER = Path(__file__).resolve().parents[1]


class LeanRequirement(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        root = self.root
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Gate test")
        self.git("config", "user.email", "gate-test@example.invalid")
        (root / "just").mkdir()
        for module in ("extract_cache.py", "lean_environment.py", "machine_lock.py", "source_stamp.py"):
            shutil.copyfile(DRIVER / module, root / "just" / module)
        self.write_driver(build_step=True)
        (root / "lean").mkdir()
        (root / "lean" / "Verin.lean").write_text("-- library\n", encoding="utf-8")
        (root / "readme.txt").write_text("Documentation\n", encoding="utf-8")
        self.git("add", ".")
        self.git("commit", "-qm", "Base")
        self.git("switch", "-qc", "candidate")
        # A clean checkout to build in, as `--lean-build` expects.
        self.other = Path(self.enterContext(TemporaryDirectory())) / "build"
        self.git("worktree", "add", "-q", "--detach", str(self.other), "main")
        self.lean_dir = self.other / "lean"

    def test_a_change_outside_lean_needs_no_lean_build(self):
        self.commit("readme.txt", "Edited\n")
        self.assertEqual(self.gate().returncode, 0)
        self.assertEqual(self.steps(), ["check"])

    def test_a_lean_change_fails_without_the_lean_build(self):
        self.commit("lean/Verin.lean", "theorem t : True := sorry\n")
        result = self.gate()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("--lean-build", result.stdout)
        self.assertEqual(self.last()["failed"], "lean-preflight")
        self.assertEqual(self.steps(), ["lean-preflight"])  # before any other step

    def test_a_lean_change_passes_with_the_lean_build_of_the_gated_commit(self):
        self.commit("lean/Verin.lean", "theorem t : True := trivial\n")
        result = self.gate("--lean-build", str(self.lean_dir))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(self.steps(), ["check", "lean-build"])
        self.assertEqual(
            self.git("-C", str(self.other), "rev-parse", "HEAD"), self.git("rev-parse", "HEAD")
        )

    def test_the_lean_build_must_actually_run(self):
        # A gate whose steps lost the Lean build still fails when lean/ changed.
        self.write_driver(build_step=False)
        self.git("commit", "-qam", "Drop the build step")
        self.commit("lean/Verin.lean", "theorem t : True := trivial\n")
        result = self.gate("--lean-build", str(self.lean_dir))
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(self.last()["failed"], "lean-build")

    def test_uncommitted_lean_changes_fail(self):
        (self.root / "lean" / "Extra.lean").write_text("axiom bad : False\n", encoding="utf-8")
        result = self.gate("--lean-build", str(self.lean_dir))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("uncommitted", result.stdout)
        self.assertEqual(self.last()["failed"], "lean-preflight")

    def test_a_dirty_build_directory_is_refused(self):
        self.commit("lean/Verin.lean", "theorem t : True := trivial\n")
        before = self.git("-C", str(self.other), "rev-parse", "HEAD")
        stray = self.lean_dir / "Stray.lean"
        stray.write_text("axiom bad : False\n", encoding="utf-8")
        result = self.gate("--lean-build", str(self.lean_dir))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Stray.lean", result.stdout)
        self.assertEqual(self.last()["failed"], "lean-preflight")
        # Nothing was checked out over the stray file.
        self.assertEqual(self.git("-C", str(self.other), "rev-parse", "HEAD"), before)
        stray.unlink()
        (self.lean_dir / "Verin.lean").write_text("-- edited\n", encoding="utf-8")
        self.assertNotEqual(self.gate("--lean-build", str(self.lean_dir)).returncode, 0)

    def test_lake_build_outputs_do_not_make_the_directory_dirty(self):
        self.commit("lean/Verin.lean", "theorem t : True := trivial\n")
        (self.lean_dir / ".lake" / "build").mkdir(parents=True)
        (self.lean_dir / ".lake" / "build" / "Verin.olean").write_bytes(b"built")
        result = self.gate("--lean-build", str(self.lean_dir))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_the_build_directory_must_be_a_checkouts_lean_folder(self):
        self.commit("lean/Verin.lean", "theorem t : True := trivial\n")
        result = self.gate("--lean-build", str(self.other))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("not the `lean/` folder", result.stdout)

    def test_a_landing_with_lean_changes_needs_the_lean_build(self):
        self.commit("lean/Verin.lean", "theorem t : True := trivial\n")
        self.git("switch", "-q", "main")
        before = self.git("rev-parse", "HEAD")
        result = self.gate("--merge", "candidate")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(self.git("rev-parse", "main"), before)
        self.assertEqual(self.git("branch", "--show-current"), "main")
        result = self.gate("--merge", "candidate", "--lean-build", str(self.lean_dir))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(self.git("rev-parse", "main"), self.git("rev-parse", "candidate"))

    def commit(self, name, text):
        (self.root / name).write_text(text, encoding="utf-8")
        self.git("commit", "-qam", f"Edit {name}")

    def gate(self, *args):
        return subprocess.run(
            [sys.executable, "just/gate.py", *args],
            cwd=self.root, capture_output=True, text=True,
            env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"},
        )

    def last(self):
        logs = list((self.root / ".git" / "cedar-gate-history").glob("*.jsonl"))
        self.assertEqual(len(logs), 1)
        return json.loads(logs[0].read_text(encoding="utf-8").splitlines()[-1])

    def steps(self):
        return [step["name"] for step in self.last()["steps"] if step["name"] != "merge"]

    def git(self, *args):
        return subprocess.run(
            ["git", *args], cwd=self.root, check=True, capture_output=True, text=True,
        ).stdout.strip()

    def write_driver(self, *, build_step):
        source = (DRIVER / "gate.py").read_text(encoding="utf-8")
        # Only the expensive checks are replaced: the Lean requirement, the
        # build directory checks and its checkout are the real gate code.
        build = (
            "    if lean_build is not None:\n"
            "        yield ('lean-build', [sys.executable, '-c', 'pass'], lean_build)\n"
        ) if build_step else ""
        definition = (
            "def steps(jobs, lean_build, *rest):\n"
            "    yield ('check', [sys.executable, '-c', 'pass'], ROOT)\n"
            f"{build}\n\n"
        )
        (self.root / "just" / "gate.py").write_text(
            source.replace('if __name__ == "__main__":', definition + 'if __name__ == "__main__":'),
            encoding="utf-8",
        )


if __name__ == "__main__":
    unittest.main()
