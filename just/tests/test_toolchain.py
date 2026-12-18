"""The toolchain check: Charon and Aeneas on PATH must be built from the
pinned Aeneas revision and the Charon revision it names."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import toolchain  # noqa: E402


def git(directory: Path, *arguments: str) -> str:
    return subprocess.run(["git", *arguments], cwd=directory, check=True,
                          capture_output=True, text=True).stdout.strip()


class Toolchain(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(TemporaryDirectory()))
        self.charon = self.repository("charon", {"bin/charon": "", "README": "charon"})
        self.charon_rev = git(self.charon, "rev-parse", "HEAD")
        self.aeneas = self.repository("aeneas", {
            "bin/aeneas": "", "charon-pin": f"# the Charon commit\n{self.charon_rev}\n",
        })
        self.aeneas_rev = git(self.aeneas, "rev-parse", "HEAD")
        self.project = self.base / "project"
        (self.project / "lean").mkdir(parents=True)
        self.pin(self.aeneas_rev)
        path = os.pathsep.join([str(self.aeneas / "bin"), str(self.charon / "bin"), os.environ["PATH"]])
        self.enterContext(mock.patch.dict(os.environ, {"PATH": path}))
        self.enterContext(mock.patch.object(toolchain, "ROOT", self.project))

    def repository(self, name: str, files: dict[str, str]) -> Path:
        root = self.base / name
        for relative, text in files.items():
            (root / relative).parent.mkdir(parents=True, exist_ok=True)
            (root / relative).write_text(text, encoding="utf-8")
            if relative.startswith("bin/"):
                (root / relative).chmod(0o755)
        git(root, "init", "-q")
        git(root, "add", ".")
        git(root, "-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-q", "-m", "x")
        return root

    def pin(self, rev: str) -> None:
        manifest = {"packages": [{"name": "aeneas", "type": "git", "rev": rev}]}
        (self.project / "lean" / "lake-manifest.json").write_text(json.dumps(manifest), encoding="utf-8")

    def test_matching_binaries_pass(self):
        self.assertIsNone(toolchain.problem())

    def test_an_aeneas_at_another_commit_fails(self):
        self.pin("0" * 40)
        self.assertIn("but the pin is", toolchain.problem())

    def test_a_charon_other_than_the_pinned_one_fails(self):
        (self.aeneas / "charon-pin").write_text("1" * 40 + "\n", encoding="utf-8")
        git(self.aeneas, "-c", "user.name=t", "-c", "user.email=t@example.invalid",
            "commit", "-q", "-am", "repin")
        self.pin(git(self.aeneas, "rev-parse", "HEAD"))
        self.assertIn("`charon` is built from", toolchain.problem())

    def test_tracked_changes_in_a_tool_checkout_fail(self):
        (self.charon / "README").write_text("edited", encoding="utf-8")
        self.assertIn("has tracked changes", toolchain.problem())

    def test_a_missing_binary_fails(self):
        with mock.patch.dict(os.environ, {"PATH": str(self.charon / "bin")}):
            self.assertIn("`aeneas` is not on PATH", toolchain.problem())


if __name__ == "__main__":
    unittest.main()
