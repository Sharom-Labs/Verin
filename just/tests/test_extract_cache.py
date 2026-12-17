"""Exercise cache decisions without invoking the real extractors."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import extract_cache as cache
import extract_model as model


class ExtractionCache(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.common = self.root / 'git-common'
        self.step = 'extract-elementary'
        package, script, self.output = cache.EXTRACTIONS[self.step]
        self.source = self.put(f'crates/{package.removeprefix("cedar-")}/lib.rs', '1')
        self.kernel = self.put('crates/kernel/lib.rs', 'original kernel source')
        self.put(self.output, 'lean\n')
        for file in (script, *cache.DRIVER_FILES):
            self.put(file, 'script')
        self.tools = {name: self.put(f'bin/{name}', name)
                      for name in ('charon', 'charon-driver', 'aeneas')}
        self.enterContext(patch.object(cache, 'ROOT', self.root))
        self.enterContext(patch.object(model, 'ROOT', self.root))
        self.enterContext(patch.object(cache.shutil, 'which', side_effect=self.tools.get))
        self.enterContext(patch('machine_lock._lock_path',
                                side_effect=lambda name: self.root / f'{name}.lock'))
        self.commands = []
        self.enterContext(patch.object(model.subprocess, 'run', side_effect=self.run_tool))
        self.lean = 'lean\n'

    def put(self, name, value):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(value, encoding='utf-8')
        return path

    def run_tool(self, command, **_):
        self.commands.append(command[0])
        if command[0] == 'charon':
            file = {'id': 0, 'name': {'Local': str(self.kernel.relative_to(self.root))},
                    'crate_name': 'kernel', 'contents': self.kernel.read_text()}
            Path(command[-1]).write_text(json.dumps({
                'charon_version': '0.1.343', 'has_errors': False,
                'translated': {'files': [file], 'body': int(self.source.read_text())},
            }), encoding='utf-8')
        elif command[0] == 'aeneas':
            (Path(command[-1]) / 'Model.lean').write_text(self.lean, encoding='utf-8')
        else:
            self.fail(f'unexpected command: {command}')
        return subprocess.CompletedProcess(command, 0)

    def check(self, expected, cached=True):
        argv = [self.step, '--check']
        if cached:
            argv += ['--gate-cache', str(self.common)]
        self.commands.clear()
        with patch.object(sys, 'argv', argv):
            model.extract(self.step, (), lambda text: text, 'test extraction')
        self.assertEqual(self.commands, expected)

    def test_missing_source_disables_the_source_hit(self):
        source = str(self.source.relative_to(self.root)).encode()
        listing = subprocess.CompletedProcess([], 0, stdout=source + b"\0")
        dependencies = [self.source.parent]
        with (patch.object(cache.Fingerprints, '_shared', return_value=b'config'),
              patch.object(cache.Fingerprints, '_graph'),
              patch.object(cache.Fingerprints, '_crate_directories', return_value=dependencies),
              patch.object(cache.subprocess, 'run', return_value=listing)):
            fingerprint = cache.Fingerprints({}).of(self.step)
            self.assertIsNotNone(fingerprint)
            cache.record_pass(self.common, self.step, fingerprint)
            self.assertTrue(cache.passed_before(self.common, self.step, fingerprint))
            self.source.unlink()
            unavailable = cache.Fingerprints({}).of(self.step)
            self.assertFalse(cache.passed_before(self.common, self.step, unavailable))

    def test_kernel_only_change_skips_aeneas_but_body_edit_runs_it(self):
        self.check(['charon', 'aeneas'])
        self.kernel.write_text('edited outside extracted code', encoding='utf-8')
        self.check(['charon'])
        self.source.write_text('2', encoding='utf-8')
        self.check(['charon', 'aeneas'])
        self.check(['charon'])

    def test_tool_and_model_changes_invalidate_a_pass(self):
        self.check(['charon', 'aeneas'])
        for name, tool in self.tools.items():
            with self.subTest(tool=name):
                tool.write_text('new binary', encoding='utf-8')
                self.check(['charon', 'aeneas'])
                self.check(['charon'])
        self.lean = 'new lean\n'
        self.put(self.output, self.lean)
        self.check(['charon', 'aeneas'])

    def test_unreadable_inputs_and_forced_checks_run(self):
        self.check(['charon', 'aeneas'])
        self.tools['aeneas'].unlink()
        self.check(['charon', 'aeneas'])
        self.put('bin/aeneas', 'aeneas')
        self.check(['charon'])
        self.check(['charon', 'aeneas'], cached=False)

    def test_failed_comparison_cannot_seed_a_skip(self):
        self.lean = 'stale\n'
        with self.assertRaisesRegex(SystemExit, 'Stale'):
            self.check(['charon', 'aeneas'])
        self.lean = 'lean\n'
        self.check(['charon', 'aeneas'])
        self.check(['charon'])

    def test_unknown_llbc_format_is_preserved_and_not_cached(self):
        llbc = self.put('model.llbc', '{"charon_version":"future"}')
        self.assertFalse(cache.normalize_llbc(llbc))
        self.assertEqual(llbc.read_text(encoding='utf-8'), '{"charon_version":"future"}')
