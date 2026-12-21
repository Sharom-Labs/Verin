"""The linked definitions and their import direction survive partitioning."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from extract_leaves import module, partition


class LeafLayout(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.model = Path('lean/Verin/Generated/Model.lean')
        self.manifest = Path('core.txt')
        (self.root / self.manifest).write_text('existing\n', encoding='utf-8')
        self.prologue = ('module\npublic import Aeneas\n@[expose] public section\n'
                         'namespace fixture\n\n')
        self.existing = self.decl('existing', '1')
        self.end = 'end fixture\n'

    @staticmethod
    def decl(name, body, doc=''):
        return f'/-- [fixture::{name}] {doc}-/\ndef {name} : Nat := {body}\n\n'

    def split(self, body, external=()):
        return partition(self.root, self.model, self.manifest, external,
                         self.prologue + body + self.end)

    def test_extending_a_leaf_build_does_not_edit_core_or_sibling(self):
        first = self.split(self.existing + self.decl('first', 'existing'))
        second = self.split(self.existing + self.decl('first', 'existing')
                            + self.decl('second', 'fixture.first'))
        self.assertEqual(first[self.model], self.prologue + self.existing + self.end)
        self.assertEqual({p: second[p] for p in first}, first)
        [one] = first.keys() - {self.model}
        [two] = second.keys() - first.keys()
        self.assertIn(f'public import {module(one)}\n', second[two])
        self.assertNotIn(f'public import {module(two)}\n', second[one])

    def test_new_core_prerequisite_and_mutual_declarations_stay_together(self):
        new = self.decl('helper', '7')
        existing = self.decl('existing', 'helper')
        mutual = ('mutual\n\n' + self.decl('left', 'right')
                  + self.decl('right', 'left') + 'end\n\n')
        artifacts = self.split(new + existing + mutual)
        self.assertEqual(artifacts[self.model], self.prologue + new + existing + self.end)
        [leaf] = artifacts.keys() - {self.model}
        self.assertIn(mutual, artifacts[leaf])

    def test_only_consumers_of_an_upstream_leaf_import_it(self):
        upstream = Path('lean/Verin/Upstream/Leaves/Fn_value.lean')
        target = self.root / upstream
        target.parent.mkdir(parents=True)
        target.write_text((self.prologue + self.decl('value', '1') + self.end)
                          .replace('namespace fixture', 'namespace upstream')
                          .replace('end fixture', 'end upstream'), encoding='utf-8')
        artifacts = self.split(self.existing + self.decl('uses_value', 'upstream.value')
                               + self.decl('ignores_value', 'existing', 'upstream.value '), [upstream])
        imported_by = [text for text in artifacts.values() if f'public import {module(upstream)}\n' in text]
        self.assertEqual(len(imported_by), 1)
        self.assertIn('def uses_value', imported_by[0])
