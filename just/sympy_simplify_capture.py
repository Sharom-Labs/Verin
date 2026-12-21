"""Record direct simplification calls made by a local SymPy pytest checkout.

This is the reference-generation command, not a dependency of replay. A test
module is instrumented at import, so local aliases and bound methods work and
nested calls in the simplifier itself are not counted as independent tests.
The checkout is not modified. Use SymPy's pytest environment to run this.
"""

import argparse
import ast
import functools
import importlib.abc
import importlib.machinery
import inspect
import json
import os
import signal
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

OPERATIONS = frozenset('''
    simplify trigsimp trigsimp_groebner radsimp powsimp logcombine cancel together
    ratsimp ratsimpmodprime powdenest sqrtdenest combsimp gammasimp besselsimp
    hypersimp hypersimilar hyperexpand nsimplify signsimp posify separatevars
    factor factor_terms factor_nc collect rcollect collect_const collect_abs
    apart apart_list apart_undetermined_coeffs exptrigsimp fu nc_simplify
    inversecombine kroneckersimp sum_simplify product_simplify simplify_logic
    dotprodsimp constantsimp nthroot fraction denom numer
'''.split())
LIMIT = 10
_BIND = '_verin_simplification_capture_bind'


class CallLimit(Exception):
    """A reference invocation did not finish within the wall-time budget."""


class TestLimit(BaseException):
    """Bound test code outside measured calls without treating it as a result."""


def alarm(seconds, exception):
    """Arm a deadline and restore any enclosing deadline, less elapsed time."""
    from contextlib import contextmanager

    @contextmanager
    def deadline():
        def expired(*_):
            raise exception()

        start = time.monotonic()
        old_handler = signal.signal(signal.SIGALRM, expired)
        old_delay, interval = signal.setitimer(signal.ITIMER_REAL, seconds)
        try:
            yield
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, old_handler)
            if old_delay:
                signal.setitimer(signal.ITIMER_REAL, max(0.001, old_delay - (time.monotonic() - start)), interval)

    return deadline()


class Instrument(ast.NodeTransformer):
    def visit_Call(self, node):
        self.generic_visit(node)
        # The binder returns the *original* callable for everything other
        # than a target operation. In particular super(), locals() and eval()
        # still execute in their original frame.
        node.func = ast.copy_location(ast.Call(
            func=ast.Name(id=_BIND, ctx=ast.Load()),
            args=[node.func, ast.Constant(node.lineno), ast.Constant(node.col_offset)],
            keywords=[],
        ), node.func)
        return node


class TestLoader(importlib.machinery.SourceFileLoader):
    def __init__(self, name, path, recorder):
        super().__init__(name, path)
        self.recorder = recorder

    def exec_module(self, module):
        path = str(Path(self.path).relative_to(self.recorder.checkout))
        module.__dict__[_BIND] = functools.partial(self.recorder.bind, path)
        tree = Instrument().visit(ast.parse(self.get_data(self.path), filename=self.path))
        exec(compile(ast.fix_missing_locations(tree), self.path, 'exec', dont_inherit=True), module.__dict__)


class TestFinder(importlib.abc.MetaPathFinder):
    def __init__(self, recorder):
        self.recorder = recorder

    def find_spec(self, fullname, path, target=None):
        if not fullname.rsplit('.', 1)[-1].startswith('test_'):
            return None
        spec = importlib.machinery.PathFinder.find_spec(fullname, path)
        if not spec or not isinstance(spec.loader, importlib.machinery.SourceFileLoader):
            return None
        if not Path(spec.origin).is_relative_to(self.recorder.checkout / 'sympy'):
            return None
        spec.loader = TestLoader(fullname, spec.origin, self.recorder)
        return spec


class Recorder:
    def __init__(self, checkout, output):
        self.checkout = checkout
        self.output = output
        self.test = None
        self.counts = Counter()

    def emit(self, row):
        self.output.write(json.dumps(row, ensure_ascii=True, allow_nan=False) + '\n')

    def bind(self, path, fn, line, column):
        # Restrict introspection to actual Python functions and methods; a
        # callable object may implement effectful attribute access.
        if not (inspect.isfunction(fn) or inspect.ismethod(fn)):
            return fn
        name = fn.__name__
        if name not in OPERATIONS or not (fn.__module__ or '').startswith('sympy.'):
            return fn
        if fn.__module__.startswith(('sympy.ntheory', 'sympy.crypto')):
            return fn

        def call(*args, **kwargs):
            site = f'{path}:{line}:{column}'
            key = (self.test, site)
            self.counts[key] += 1
            row = dict(kind='call', site=site, test=self.test, ordinal=self.counts[key],
                       operation=name, implementation=f'{fn.__module__}.{fn.__qualname__}')
            receiver = fn.__self__ if inspect.ismethod(fn) else None
            try:
                row['args'] = [encode(v) for v in ((receiver,) + args if receiver is not None else args)]
                row['kwargs'] = {k: encode(v) for k, v in kwargs.items()}
            except Exception as exc:
                row['input_error'] = type(exc).__name__
            if name == 'factor' and row.get('args') and row['args'][0].get('type') in ('int', 'Integer'):
                return fn(*args, **kwargs)  # This corpus is about symbolic expressions.
            start = time.perf_counter_ns()
            elapsed = 0
            try:
                with alarm(LIMIT, CallLimit):
                    start = time.perf_counter_ns()
                    try:
                        value = fn(*args, **kwargs)
                    finally:
                        elapsed = time.perf_counter_ns() - start
            except BaseException as exc:
                row.update(status='timeout' if isinstance(exc, CallLimit) else 'raised',
                           error=type(exc).__name__, wall_ns=elapsed)
                self.emit(row)
                raise
            row.update(status='ok', wall_ns=elapsed)
            try:
                row['answer'] = encode(value)
            except Exception as exc:
                row.update(status='unserializable-result', error=type(exc).__name__)
            self.emit(row)
            return value

        return call


def encode(value):
    """Inert reference data, not a pickle or executable Python expression."""
    from sympy import Basic, Float, Integer, Rational, Symbol
    from sympy.matrices.matrixbase import MatrixBase
    from sympy.core.function import UndefinedFunction

    cls = type(value)
    if isinstance(value, Symbol):
        return dict(type=cls.__name__, name=value.name, assumptions=value.assumptions0,
                    **({'index': value.dummy_index} if cls.__name__ == 'Dummy' else {}))
    if isinstance(value, Integer):
        return dict(type='Integer', value=str(int(value)))
    if isinstance(value, Rational):
        return dict(type='Rational', numerator=str(value.p), denominator=str(value.q))
    if isinstance(value, Float):
        return dict(type='Float', value=str(value), precision=value._prec,
                    binary=list(value._mpf_))
    if isinstance(value, MatrixBase) or getattr(value, 'is_Matrix', False) and hasattr(value, 'tolist'):
        return dict(type='Matrix', shape=list(value.shape), args=[encode(v) for v in value])
    if isinstance(value, Basic):
        result = dict(type=value.func.__name__, args=[encode(arg) for arg in value.args])
        if isinstance(value.func, UndefinedFunction):
            result.update(type='UndefinedFunction', name=value.func.__name__)
        elif not value.args:
            result['text'] = str(value)
        return result
    if cls in (list, tuple):
        return dict(type=cls.__name__, args=[encode(v) for v in value])
    if cls is dict:
        return dict(type='dict', entries=[[encode(k), encode(v)] for k, v in value.items()])
    if cls in (str, bool, type(None)):
        return dict(type=cls.__name__, value=value)
    if cls in (int, float, complex):
        return dict(type=cls.__name__, value=str(value))
    if inspect.isfunction(value) or inspect.isclass(value):
        return dict(type='callable', module=value.__module__, name=value.__qualname__)
    return dict(type='opaque', module=cls.__module__, name=cls.__qualname__, text=str(value))


def collect(checkout, output, paths, markers):
    import pytest
    import sympy

    if not Path(sympy.__file__).is_relative_to(checkout):
        raise ValueError('Put the requested SymPy checkout first on PYTHONPATH')
    recorder = Recorder(checkout, output)
    recorder.emit(dict(kind='source', version=sympy.__version__, revision=subprocess.check_output(
        ['git', '-C', str(checkout), 'rev-parse', 'HEAD'], text=True).strip(), limit_s=LIMIT,
        paths=paths, markers=markers))

    class Plugin:
        @pytest.hookimpl(hookwrapper=True)
        def pytest_runtest_protocol(self, item):
            recorder.test = item.nodeid
            try:
                yield
            finally:
                recorder.test = None

        @pytest.hookimpl(hookwrapper=True, tryfirst=True)
        def pytest_runtest_call(self, item):
            # A stalled enclosing test must not prevent collecting the rest of
            # the suite. The measured simplification has its own shorter cap.
            with alarm(60, TestLimit):
                yield

        def pytest_runtest_logreport(self, report):
            if report.when == 'call' or report.outcome != 'passed':
                recorder.emit(dict(kind='test', test=report.nodeid, phase=report.when,
                                   outcome=report.outcome, xfail=getattr(report, 'wasxfail', None)))

        def pytest_collectreport(self, report):
            if report.outcome != 'passed':
                recorder.emit(dict(kind='collection', path=report.nodeid, outcome=report.outcome))

    finder = TestFinder(recorder)
    sys.meta_path.insert(0, finder)
    try:
        os.chdir(checkout)
        options = ['-q', '-o', 'addopts=', '--assert=plain', '--continue-on-collection-errors',
                   '--ignore=sympy/crypto']
        if markers:
            options.extend(['-m', markers])
        return pytest.main([*options, *paths], plugins=[Plugin()])
    finally:
        sys.meta_path.remove(finder)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('paths', nargs='*', default=['sympy'])
    parser.add_argument('--markers', help='run only the pytest marker expression (default: all marks)')
    args = parser.parse_args()
    if not hasattr(signal, 'setitimer'):
        parser.error('reference capture requires a POSIX wall-clock interval timer')
    with args.output.open('x', buffering=1, encoding='utf-8') as out:
        return collect(args.checkout.resolve(), out, args.paths, args.markers)


if __name__ == '__main__':
    sys.exit(main())
