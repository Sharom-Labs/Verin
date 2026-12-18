"""A lane can rename its working tree without losing staged or local work."""

import contextlib
import io
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import rename_verin


OLD = "ce" + "dar"
TITLE = OLD.title()


class RenameVerin(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.git("init", "-q")
        self.git("config", "core.autocrlf", "false")
        self.enterContext(patch.object(rename_verin, "ROOT", self.root))

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root)

    def put(self, name, value):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(value)
        return path

    def rename(self, *args):
        with (patch.object(sys, "argv", ["rename-verin", *args]),
              contextlib.redirect_stdout(io.StringIO()) as out,
              contextlib.redirect_stderr(io.StringIO()) as err):
            status = rename_verin.main()
        return status, out.getvalue() + err.getvalue()

    def test_renames_local_source_and_evidence_preserving_line_endings_and_index(self):
        staged = self.put(f"crates/{OLD}/Cargo.toml", f'name = "{OLD}"\r\n'.encode())
        self.git("add", ".")
        index = self.git("ls-files", "-s", "-z")
        staged.write_bytes(staged.read_bytes() + b"# unrelated local edit\r\n")
        source = self.put(f"crates/{OLD}/src/local.rs", f'{OLD}_value {TITLE}Proved\r\n'.encode())
        self.assertEqual(self.rename("--check")[0], 1)
        self.assertTrue(source.exists())
        self.assertEqual(self.rename()[0], 0)
        self.assertEqual(self.git("ls-files", "-s", "-z"), index)
        self.assertEqual(
            (self.root / "crates/verin/Cargo.toml").read_bytes(),
            b'name = "verin"\r\n# unrelated local edit\r\n',
        )
        self.assertEqual((self.root / "crates/verin/src/local.rs").read_bytes(),
                         b"verin_value VerinProved\r\n")
        self.assertFalse((self.root / f"crates/{OLD}").exists())
        self.assertEqual(self.rename("--check")[0], 0)
        self.assertEqual(self.rename()[0], 0)

    def test_model_requires_its_generator_but_handwritten_lean_moves_and_rewrites(self):
        old = f"import {TITLE}.Rules.Example\n".encode()
        self.put(f"lean/{TITLE}/Extracted/Arithmetic/Model.lean", old)
        self.put(f"lean/{TITLE}/Extracted/Checking/Loop.lean", old)
        historical = self.put("docs/measurements/old.md", old)
        self.assertEqual(self.rename()[0], 0)
        model = self.root / "lean/Verin/Extracted/Arithmetic/Model.lean"
        self.assertEqual(model.read_bytes(), old)
        self.assertEqual(historical.read_bytes(), old)
        self.assertEqual((self.root / "lean/Verin/Extracted/Checking/Loop.lean").read_bytes(),
                         b"import Verin.Rules.Example\n")
        rc, message = self.rename("--check")
        self.assertEqual(rc, 1)
        self.assertIn("just extract-arithmetic", message)
        model.write_bytes(b"import Verin.Rules.Example\n")
        self.assertEqual(self.rename("--check")[0], 0)

    def test_renames_only_the_product_marker_in_the_wire_header(self):
        alphabet = ", ".join(f"b'{letter}'" for letter in OLD.upper())
        rust = self.put("crates/format/src/lib.rs", (
            f"[0x89, {alphabet}, " + r"b'\r', b'\n']" + "\n"
        ).encode())
        md = self.put("docs/design/formats.md", b"before `89 43 45 44 41 52 0D 0A` after\n")
        self.assertEqual(self.rename("--check")[0], 1)
        self.assertEqual(self.rename()[0], 0)
        self.assertEqual(rust.read_bytes(), rb'*b"\x89VERIN\r\n"' + b"\n")
        self.assertEqual(md.read_bytes(), b"before `89 56 45 52 49 4E 0D 0A` after\n")
        self.assertEqual(self.rename("--check")[0], 0)

    def test_refuses_collision_before_touching_an_unrelated_edit(self):
        other = self.put("a.rs", f"use {OLD}::Expr;\n".encode())
        old = self.put(f"crates/{OLD}/Cargo.toml", b"old\n")
        new = self.put("crates/verin/Cargo.toml", b"new work\n")
        self.assertEqual(self.rename()[0], 1)
        self.assertEqual(other.read_bytes(), f"use {OLD}::Expr;\n".encode())
        self.assertEqual(old.read_bytes(), b"old\n")
        self.assertEqual(new.read_bytes(), b"new work\n")
