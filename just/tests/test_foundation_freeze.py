import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from foundation_freeze import CRATES, PIN, git, problem


class FoundationFreeze(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.git("init", "-q")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.invalid")
        for crate in CRATES:
            self.write(f"{crate}/source.rs", "original")
        self.commit()
        self.pin()
        self.base = self.commit()

    def git(self, *args):
        return git(self.root, *args)

    def write(self, path, content):
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(content, encoding="utf-8")

    def commit(self):
        self.git("add", ".")
        self.git("commit", "-qm", "test change")
        return self.git("rev-parse", "HEAD")

    def pin(self):
        self.write(PIN, json.dumps({path: self.git("rev-parse", f"HEAD:{path}") for path in CRATES}))

    def test_leaf_changes_do_not_require_a_repin(self):
        self.write("crates/leaf/source.rs", "leaf change")
        self.commit()
        self.assertIsNone(problem(self.root, self.base))

    def test_foundation_changes_require_a_committed_dedicated_repin(self):
        self.write("crates/kernel/source.rs", "new kernel")
        self.assertIn("commit", problem(self.root, self.base))
        self.commit()
        self.assertIn("frozen foundation changed", problem(self.root, self.base))
        self.pin()
        self.commit()
        self.assertIsNone(problem(self.root, self.base))
        self.write("crates/leaf/source.rs", "unrelated change")
        self.commit()
        self.assertIn("dedicated landing", problem(self.root, self.base))
