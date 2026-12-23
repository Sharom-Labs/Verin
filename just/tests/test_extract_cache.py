"""Exercise cache decisions without invoking the real extractors."""

import json
import os
from pathlib import Path
import subprocess
import sys
import time
from argparse import Namespace
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import extract_cache as cache
import extract_model as model
import gate


RUN = subprocess.run


class ExtractionCache(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.common = self.root / 'git-common'
        self.step = 'extract-elementary'
        package, script, self.output = cache.EXTRACTIONS[self.step]
        self.source = self.put(f'crates/{package.removeprefix("verin-")}/lib.rs', '1')
        self.kernel = self.put('crates/kernel/lib.rs', 'original kernel source')
        self.lean = self.lean_text(1)
        self.put(self.output, self.lean)
        self.put(cache.core_manifest(self.step), 'answer\n')
        for file in (script, *cache.DRIVER_FILES):
            self.put(file, 'script')
        self.tools = {name: self.put(f'bin/{name}', name)
                      for name in ('charon', 'charon-driver', 'aeneas')}
        self.enterContext(patch.object(cache, 'ROOT', self.root))
        self.enterContext(patch.object(model, 'ROOT', self.root))
        self.enterContext(patch.object(cache.shutil, 'which', side_effect=lambda name, **_: self.tools.get(name)))
        self.enterContext(patch('machine_lock._lock_path',
                                side_effect=lambda name: self.root / f'{name}.lock'))
        self.commands = []
        self.enterContext(patch.object(model.subprocess, 'run', side_effect=self.run_tool))
        # The fake tools are not git checkouts; test_toolchain covers the pin check.
        self.enterContext(patch.object(model, 'toolchain_problem', return_value=None))
        self.enterContext(patch.object(cache, 'toolchain_problem', return_value=None))
        suffix = '.exe' if os.name == 'nt' else ''
        for binary in ('rustc', 'cargo'):
            self.put(f'toolchain/bin/{binary}{suffix}', binary)
        self.put('toolchain/lib/rustlib/manifest-rustc-test-host', f'file:bin/rustc{suffix}\n')
        self.put('toolchain/lib/rustlib/manifest-rust-std-test-host', 'file:lib/host-std.rlib\n')
        self.put('toolchain/lib/host-std.rlib', 'host std')
        self.environment = {'HOME': str(self.root)}
        self.put('.cache/charon/miri-sysroot/nightly/lib/rustlib/test-host/lib/libcore.rmeta', 'core')

    def tool_query(self, command, _environment):
        return {
            'toolchain-path': str(self.root / 'toolchain'),
            'toolchain-version': 'nightly', '-vV': 'host: test-host\n',
        }[command[-1]]

    @staticmethod
    def lean_text(value, extra=''):
        return ('module\npublic import Aeneas\n@[expose] public section\nnamespace fixture\n\n'
                f'/-- [fixture::answer] -/\ndef answer : Nat := {value}\n\n{extra}end fixture\n')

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

    def test_source_line_shifts_leave_the_committed_model_usable(self):
        self.lean = (
            "module\npublic import Aeneas\n@[expose] public section\nnamespace fixture\n\n"
            "/-- [fixture::answer]:\n"
            "    Source: 'example.rs', lines 10:0-12:1; this code is generated "
            "from a macro invocation at: 'caller.rs', lines 14:0-14:10 -/\n"
            "def answer := 1\n\nend fixture\n"
        )
        with patch.object(sys, 'argv', [self.step]):
            model.extract(self.step, (), lambda text: text, 'test extraction')
        before = (self.root / self.output).read_bytes()
        self.lean = self.lean.replace('10:0-12:1', '11:0-13:1').replace('14:0-14:10', '16:0-16:10')
        self.check(['charon', 'aeneas'], cached=False)
        with patch.object(sys, 'argv', [self.step]):
            model.extract(self.step, (), lambda text: text, 'test extraction')
        self.assertEqual((self.root / self.output).read_bytes(), before)
        self.lean = self.lean.replace('def answer := 1', 'def answer := 2')
        with self.assertRaisesRegex(SystemExit, 'Stale'):
            self.check(['charon', 'aeneas'], cached=False)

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

    def test_llbc_hit_finishes_while_another_extraction_holds_the_lock(self):
        self.check(['charon', 'aeneas'])
        holder_code = """
from pathlib import Path
import sys
import machine_lock as locks

locks._lock_path = lambda name: Path(sys.argv[1])
with locks.machine_lock('extract'):
    print('locked', flush=True)
    sys.stdin.read()
"""
        with subprocess.Popen(
            [sys.executable, '-c', holder_code, str(self.root / 'extract.lock')],
            cwd=Path(model.__file__).parent, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            text=True,
        ) as holder:
            try:
                self.assertEqual(holder.stdout.readline().strip(), 'locked')
                with patch('machine_lock.time.sleep', side_effect=AssertionError('LLBC hit waited')):
                    self.check(['charon'])
            finally:
                holder.stdin.close()
                try:
                    holder.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    holder.kill()
                    holder.wait()
        self.assertEqual(holder.returncode, 0)

    def test_lockfile_only_change_rechecks_charon_but_reuses_aeneas_pass(self):
        lockfile = self.put('Cargo.lock', '# first resolution\n')
        source = str(self.source.relative_to(self.root)).encode()
        listing = subprocess.CompletedProcess([], 0, stdout=source + b"\0")

        def source_key():
            with (patch.object(cache, '_run', side_effect=self.tool_query),
                  patch.object(cache.Fingerprints, '_graph'),
                  patch.object(cache.Fingerprints, '_crate_directories', return_value=[self.source.parent]),
                  patch.object(cache.subprocess, 'run', return_value=listing)):
                return cache.Fingerprints(self.environment).of(self.step)

        old = source_key()
        self.assertIsNotNone(old)
        cache.record_pass(self.common, self.step, old)
        self.check(['charon', 'aeneas'])
        lockfile.write_text('# second resolution\n', encoding='utf-8')
        new = source_key()
        self.assertIsNotNone(new)
        self.assertFalse(cache.passed_before(self.common, self.step, new))
        self.check(['charon'])

    def test_gate_reuses_aeneas_pass_when_source_key_is_unavailable(self):
        self.check(['charon', 'aeneas'])
        self.commands.clear()

        def run(command, **kwargs):
            if command[0] == self.step:
                with patch.object(sys, 'argv', command):
                    model.extract(self.step, (), lambda text: text, 'test extraction')
                return subprocess.CompletedProcess(command, 0, stdout='')
            return self.run_tool(command, **kwargs)

        args = Namespace(jobs=2, lean_build=None, restart_baselines=False,
                         no_skip=False, detail=False)
        with (patch.object(gate, 'steps', return_value=[(self.step, [self.step, '--check'], self.root)]),
              patch.object(gate, 'common_directory', return_value=self.common),
              patch.object(gate, 'git', return_value='head'),
              patch.object(gate, 'lean_preflight', return_value=(None, False)),
              patch.object(gate, 'append_history'),
              patch.object(cache.Fingerprints, '__init__', return_value=None),
              patch.object(cache.Fingerprints, 'of', return_value=None),
              patch.object(gate.subprocess, 'run', side_effect=run)):
            self.assertEqual(gate.gate_steps(args, [], time.perf_counter(), [], None), 0)
        self.assertEqual(self.commands, ['charon'])

    def test_source_hit_checks_dependencies_and_the_generated_model(self):
        # A directory symlink is the normal layout for the shared licenses.
        # Files in the dependency still have to invalidate a passing check.
        licenses = self.put('LICENSES/license.txt', 'license')
        try:
            (self.source.parent / 'LICENSES').symlink_to(licenses.parent, target_is_directory=True)
        except OSError as failure:
            self.skipTest(f'creating a directory symlink is unsupported: {failure}')
        external = Path(self.enterContext(TemporaryDirectory())) / 'lib.rs'
        external.write_text('original build dependency', encoding='utf-8')
        RUN(['git', 'init', '-q', self.root], check=True, capture_output=True)
        graph = {
            'packages': {
                name: {'name': name, 'manifest_path': str(file.parent / 'Cargo.toml')}
                for name, file in [('verin-elementary-functions', self.source),
                                   ('verin-kernel', self.kernel), ('external', external)]
            },
            'nodes': {
                'verin-elementary-functions': {'deps': [
                    {'pkg': 'verin-kernel', 'dep_kinds': [{'kind': None}]},
                ]},
                'verin-kernel': {'deps': [{'pkg': 'external', 'dep_kinds': [{'kind': 'build'}]}]},
                'external': {'deps': []},
            },
        }

        def run(command, **kwargs):
            if command[0] == 'git':
                return RUN(command, **kwargs)
            if command[0] != self.step:
                return self.run_tool(command, **kwargs)
            with patch.object(sys, 'argv', command):
                try:
                    model.extract(self.step, (), lambda text: text, 'test extraction')
                except SystemExit as failure:
                    return subprocess.CompletedProcess(command, 1, stdout=str(failure))
            return subprocess.CompletedProcess(command, 0, stdout='')

        args = Namespace(jobs=2, lean_build=None, restart_baselines=False,
                         no_skip=False, detail=False)
        with (patch.object(gate, 'steps', return_value=[(self.step, [self.step, '--check'], self.root)]),
              patch.object(gate, 'common_directory', return_value=self.common),
              patch.object(gate, 'environment', return_value=self.environment),
              patch.object(gate, 'git', return_value='head'),
              patch.object(gate, 'lean_preflight', return_value=(None, False)),
              patch.object(gate, 'append_history'),
              patch.object(cache, '_run', side_effect=self.tool_query),
              patch.object(cache.Fingerprints, '_graph', return_value=graph),
              patch.object(gate.subprocess, 'run', side_effect=run)):
            def check(expected, calls):
                self.commands.clear()
                self.assertEqual(gate.gate_steps(args, [], time.perf_counter(), [], None), expected)
                self.assertEqual(self.commands, calls)

            check(0, ['charon', 'aeneas'])
            check(0, [])
            for dependency in (self.kernel, external):
                with self.subTest(dependency=dependency):
                    dependency.write_text('a changed dependency', encoding='utf-8')
                    check(0, ['charon'])
                    check(0, [])
            self.put(self.output, self.lean_text(2))
            check(1, ['charon', 'aeneas'])
            # A failed comparison must not turn the next attempt into a hit.
            check(1, ['charon', 'aeneas'])
            self.put(self.output, self.lean)
            check(0, [])

    def test_tool_and_model_changes_invalidate_a_pass(self):
        self.check(['charon', 'aeneas'])
        for name, tool in self.tools.items():
            with self.subTest(tool=name):
                tool.write_text('new binary', encoding='utf-8')
                self.check(['charon', 'aeneas'])
                self.check(['charon'])
        self.lean = self.lean_text(2)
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
        self.lean = self.lean_text(2)
        with self.assertRaisesRegex(SystemExit, 'Stale'):
            self.check(['charon', 'aeneas'])
        self.lean = self.lean_text(1)
        self.check(['charon', 'aeneas'])
        self.check(['charon'])

    def test_unknown_llbc_format_is_preserved_and_not_cached(self):
        llbc = self.put('model.llbc', '{"charon_version":"future"}')
        self.assertFalse(cache.normalize_llbc(llbc))
        self.assertEqual(llbc.read_text(encoding='utf-8'), '{"charon_version":"future"}')

    def test_leaf_edits_additions_and_removals_miss_both_caches(self):
        self.lean = self.lean_text(1, '/-- [fixture::next] -/\ndef next := answer + 1\n\n')
        with patch.object(sys, 'argv', [self.step]):
            model.extract(self.step, (), lambda text: text, 'test extraction')
        [leaf] = cache.leaf_paths(self.step)
        self.check(['charon', 'aeneas'])
        self.check(['charon'])
        listing = subprocess.CompletedProcess([], 0, stdout=b'')
        with (patch.object(cache.Fingerprints, '_shared', return_value=b'config'),
              patch.object(cache.Fingerprints, '_graph'),
              patch.object(cache.Fingerprints, '_crate_directories', return_value=[self.source.parent]),
              patch.object(cache.subprocess, 'run', return_value=listing)):
            fingerprints = cache.Fingerprints({})
            original = fingerprints.of(self.step)
            self.assertIsNotNone(original)
        text = (self.root / leaf).read_text()
        mutations = (
            lambda: (self.root / leaf).unlink(),
            lambda: self.put(leaf, text.replace('answer + 1', 'answer + 2')),
            lambda: self.put(leaf.with_name('Surplus.lean'), text),
        )
        for mutate in mutations:
            with self.subTest(mutation=mutate):
                mutate()
                with (patch.object(cache.Fingerprints, '_crate_directories', return_value=[self.source.parent]),
                      patch.object(cache.subprocess, 'run', return_value=listing)):
                    self.assertNotEqual(fingerprints.of(self.step), original)
                with self.assertRaisesRegex(SystemExit, 'Stale generated Lean'):
                    self.check(['charon', 'aeneas'])
                with patch.object(sys, 'argv', [self.step]):
                    model.extract(self.step, (), lambda text: text, 'test extraction')
                self.check(['charon'])
