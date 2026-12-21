# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Fixed-precision counterpart to the near-one-second size pass."""

import argparse
import json
import re
import statistics
import time
from fractions import Fraction
from pathlib import Path

import mathematica_kernel as kernel
import mathematica_verin as verin
from bench_mathematica import side_summary
from mathematica_scaling import CALL_LIMIT, report
from mathematica_scaling_run import Budget, PASS_LIMIT

DIGITS = (50, 100, 1_000, 10_000)
# Same exact arguments on both sides. Neither side gets a machine float.
SCALARS = {
    'exp_real': ('exp(5/4)', 'Exp[5/4]'),
    'exp_algebraic': ('exp(sqrt(2))', 'Exp[Sqrt[2]]'),
    'exp_complex': ('exp(5/4+3/8*I)', 'Exp[5/4+3/8 I]'),
    'log_algebraic': ('log((sqrt(2)+1)/3)', 'Log[(Sqrt[2]+1)/3]'),
    'log_complex': ('log(5/4+3/8*I)', 'Log[5/4+3/8 I]'),
    'sin_algebraic': ('sin(sqrt(2))', 'Sin[Sqrt[2]]'),
    'cos_complex': ('cos(5/4+3/8*I)', 'Cos[5/4+3/8 I]'),
    'atan_algebraic': ('arctan(sqrt(2)/4)', 'ArcTan[Sqrt[2]/4]'),
    'atan_complex': ('arctan(5/4+3/8*I)', 'ArcTan[5/4+3/8 I]'),
    'asin_complex': ('arcsin(3/8+5/8*I)', 'ArcSin[3/8+5/8 I]'),
    'sqrt_complex': ('sqrt(5/4+3/8*I)', 'Sqrt[5/4+3/8 I]'),
    'cube_root': ('(5/4)^(1/3)', '(5/4)^(1/3)'),
    'power_complex': ('(5/4+3/8*I)^(3/8+5/8*I)', '(5/4+3/8 I)^(3/8+5/8 I)'),
    'pi': ('pi', 'Pi'),
    'euler_number': ('E', 'E'),
    'log_two': ('log(2)', 'Log[2]'),
    'gamma_half': ('gamma(3/2)', 'Gamma[3/2]'),
    'gamma_general': ('gamma(7/6)', 'Gamma[7/6]'),
    'erf': ('error_function(5/4)', 'Erf[5/4]'),
    'erfc': ('complementary_error_function(5/4)', 'Erfc[5/4]'),
    'bessel_j': ('bessel_j(1,5/4)', 'BesselJ[1,5/4]'),
}
MATRICES = {'determinant': 24, 'linear_solve': 8}
FAMILIES = tuple(SCALARS) + tuple(MATRICES)


def request(name, digits):
    if name in SCALARS:
        verin_expr, wolfram_expr = SCALARS[name]
        return {'operation': 'numeric', 'expressions': [verin_expr], 'digits': digits}, wolfram_expr, 1
    size = MATRICES[name]
    # Strict diagonal dominance makes nonsingularity independent of precision.
    matrix = [[str(size + 1) if i == j else f'{1+(17*i+31*j+3*i*j)%83}/{89+(11*i+23*j)%19}'
               for j in range(size)] for i in range(size)]
    req = {'operation': 'numeric_' + name, 'matrix': matrix, 'digits': digits}
    a = '{' + ','.join('{' + ','.join(row) + '}' for row in matrix) + '}'
    if name == 'determinant':
        return req, f'Det[{a}]', 1
    b = [f'{(i+1)**2}/{2*i+1}' for i in range(size)]
    req['right_side'] = [[v] for v in b]
    return req, f'LinearSolve[{a},{{{",".join(b)}}}]', size


RATIONAL = re.compile(r'-?\d+(?:/[1-9]\d*)?\Z', re.ASCII)


def exact_endpoint(text):
    if not isinstance(text, str) or not RATIONAL.fullmatch(text):
        raise ValueError('not an exact rational')

    def integer(digits):
        # Parse local high-precision results without disabling Python's
        # interpreter-wide limit on direct decimal integer conversion.
        # 512 is below the smallest nonzero limit CPython allows.
        negative = digits.startswith('-')
        digits = digits.removeprefix('-')
        value = 0
        for index in range(0, len(digits), 512):
            chunk = digits[index:index + 512]
            value = value * 10**len(chunk) + int(chunk)
        return -value if negative else value

    numerator, slash, denominator = text.partition('/')
    return Fraction(integer(numerator), integer(denominator) if slash else 1)


def witness(boxes, count):
    """Decode exact rational rectangle endpoints, in result order."""
    if not isinstance(boxes, list) or len(boxes) != count:
        raise ValueError('incorrect number of result enclosures')
    rows = []
    for box in boxes:
        if not isinstance(box, list) or len(box) not in (1, 2):
            raise ValueError('not a real or complex enclosure')
        parts = []
        for pair in box:
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValueError('not an interval')
            parts.append(tuple(map(exact_endpoint, pair)))
        if len(parts) == 1:
            parts.append((Fraction(0), Fraction(0)))
        rows.append(parts)
    return rows


def contains_reference(boxes, reference, digits):
    if not isinstance(reference, list) or len(reference) != len(boxes):
        return False
    scale = 10**digits
    for box, point in zip(boxes, reference, strict=True):
        if not isinstance(point, list) or len(point) != 2:
            return False
        magnitude = max(abs(x) for pair in box for x in pair)
        for (lo, hi), value in zip(box, map(exact_endpoint, point), strict=True):
            if not lo <= value <= hi or (hi - lo) * scale > magnitude:
                return False
    return True


def measure(name, digits, session, budget, executable, stored=None, *, case=None):
    if case is None:
        req, expr, count = request(name, digits)
        setup, timed = '', f'N[{expr},{digits}]'
        expected = expr if name in MATRICES else f'N[{expr},{digits + 35}]'
        size = digits
    else:
        size, req, count, setup, timed, expected = case
    row = {'n': size, 'check': False, 'verin': {},
           'mathematica': stored.get('mathematica', {}) if stored else {}}

    def exchange(code):
        with budget.sample() as deadline:
            if deadline is None:
                return {'error': 'measurement budget exhausted'}
            return (session.run(code, CALL_LIMIT, deadline=deadline) or [{'error': 'no output'}])[-1]

    if not row['mathematica']:
        # The held expression keeps both evaluation and rounding in the
        # measured operation, even when the argument is an exact matrix.
        out = exchange(f'{setup}\n{{samples, v}} = verinMeasure[{timed},1,0,{CALL_LIMIT},1];\n'
                       'verinEmit[<|"samples" -> samples|>];')
        if 'error' in out:
            row['mathematica_error'] = out['error']
            if out.get('diagnostic'):
                row['mathematica_diagnostic'] = out['diagnostic']
        elif not out['samples'] or out['samples'][0].get('aborted'):
            row['mathematica_timeout'] = CALL_LIMIT
        else:
            row['mathematica'] = side_summary(out['samples'], 'seconds')

    if executable is None:
        return row
    row['verin_attempted'] = True
    with budget.sample() as deadline:
        remaining = 0 if deadline is None else deadline - time.monotonic()
        if remaining <= 0:
            row['verin_error'] = 'measurement budget exhausted'
            return row
        full_call = budget.left >= CALL_LIMIT
        reply = verin.run(dict(req, repeats=1, warm_up=False), timeout=remaining, executable=executable)
    if reply.get('error'):
        row['verin_error'] = str(reply['error'])[:300]
        if full_call and row['verin_error'].startswith('timeout after'):
            row['scaling_verin_timeout'] = CALL_LIMIT
        return row
    floor = [x for x in reply['floor_instructions'] if x is not None]
    overhead = statistics.median(floor) if floor else None
    row['verin'] = side_summary([
        {'instructions': max(0, ins - overhead) if ins is not None and overhead is not None else None,
         'seconds': wall / 1e9}
        for ins, wall in zip(reply['instructions'], reply['wall_nanoseconds'], strict=True)
    ], 'seconds')
    if not row['mathematica']:
        return row
    try:
        bounds = witness(json.loads(reply['result']), count)
    except (TypeError, ValueError) as error:
        row['check_detail'] = f'bad enclosure: {error}'
        return row
    # Exact rational matrices can produce singleton enclosures, which
    # only an exact reference can check. For other values compare the
    # exact stored dyadic of a substantially refined reference; don't
    # search for a nearby rational or round the enclosure endpoints.
    out = exchange(f'''
{setup}
ref = Flatten[{{{expected}}}];
If[Length[ref] == {count} && AllTrue[ref, NumberQ[#] && TrueQ[Precision[#] >= {digits + 8}] &],
  point[z_] := (ToString[#, InputForm] & /@ SetPrecision[{{Re[z], Im[z]}}, Infinity]);
  verinEmit[<|"reference" -> (point /@ ref)|>],
  verinEmit[<|"error" -> "reference precision not reached"|>]];''')
    try:
        row['check'] = contains_reference(bounds, out.get('reference'), digits)
    except ValueError as error:
        row['check_detail'] = f'bad reference: {error}'
        return row
    detail = 'exact reference' if name in MATRICES else 'refined reference'
    row['check_detail'] = (f'{detail} enclosed at requested width' if row['check']
                           else out.get('error', 'not enclosed at requested width'))
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--store', type=Path, required=True)
    parser.add_argument('--executable', type=Path)
    parser.add_argument('--mathematica-only', action='store_true',
                        help='save reference timings, then use --resume to pair them')
    parser.add_argument('--revision', required=True, help='commit used to build the executable')
    parser.add_argument('--only', choices=FAMILIES, action='append')
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--script-kernel', action='store_true', help='use a fresh script-mode kernel per call')
    parser.add_argument('--retry-inconclusive', action='store_true',
                        help='with --resume, recheck incomplete pairs without replacing checked rows')
    parser.add_argument('--reference-store', type=Path,
                        help='reuse completed Mathematica timings and charge their original pass')
    args = parser.parse_args()
    if args.mathematica_only == (args.executable is not None):
        parser.error('provide either --executable or --mathematica-only')
    if args.retry_inconclusive and (not args.resume or args.mathematica_only):
        parser.error('--retry-inconclusive requires --resume and --executable')
    if args.reference_store and (args.resume or args.mathematica_only):
        parser.error('--reference-store starts a fresh Verin comparison')
    executable = None if args.mathematica_only else args.executable.resolve()
    names = tuple(args.only or FAMILIES)
    if args.resume:
        store = json.loads(args.store.read_text())
        if (store['revision'], tuple(store['families'])) != (args.revision, names):
            parser.error('resume requires the same executable revision and families')
    elif args.store.exists():
        parser.error('use --resume or choose a new store')
    else:
        store = {'revision': args.revision, 'families': names, 'sweeps': {}, 'scaling_passes': {}}
    budget = Budget(PASS_LIMIT, None)
    previous = store['scaling_passes'].get('numeric-precision', {})
    budget.used = previous.get('seconds', 0)
    if args.reference_store:
        reference = json.loads(args.reference_store.read_text())
        store['reference'] = {'revision': reference['revision'],
                              'mathematica': reference['mathematica']}
        budget.used = reference['scaling_passes']['numeric-precision']['seconds']
        for name in names:
            rows = reference['sweeps'].get(name, {}).get('rows', [])
            # No previous Verin result, witness or cap can count for this executable.
            store['sweeps'][name] = {'rows': [
                {'n': r['n'], 'mathematica': r['mathematica'], 'verin': {}, 'check': False}
                for r in rows if r['n'] in DIGITS and r.get('mathematica')
            ]}

    def checkpoint():
        states = {}
        for name in names:
            rows = store['sweeps'].get(name, {}).get('rows', [])
            reference = sum(bool(r.get('mathematica')) for r in rows)
            attempted = sum(bool(r.get('verin_attempted')) for r in rows)
            checked = sum(bool(r.get('check')) for r in rows)
            states[name] = (f'{len(rows)}/{len(DIGITS)} visited; {reference} Mathematica timings, '
                            f'{attempted} Verin attempts, {checked} checked pairs' if rows else 'not visited')
        store['scaling_passes']['numeric-precision'] = {
            'seconds': budget.used, 'cap_seconds': budget.limit, 'families': states,
        }
        path = args.store.with_suffix('.tmp')
        path.write_text(json.dumps(store, indent=2) + '\n')
        path.replace(args.store)

    budget.checkpoint = checkpoint
    kernel_session = kernel.ScriptSession if args.script_kernel else kernel.Session
    with kernel_session() as session:
        if budget.left > 0:
            for attempt in range(3):
                with budget.sample() as deadline:
                    if deadline is None:
                        parser.error('budget exhausted before identifying Mathematica')
                    version = session.run('verinEmit[<|"version" -> $Version|>];', CALL_LIMIT, deadline=deadline)
                if version and 'version' in version[-1]:
                    break
                print(f'Mathematica startup attempt {attempt + 1}: {version}', flush=True)
                session.close()
            else:
                raise SystemExit('could not identify Mathematica after three capped attempts')
            found = version[-1]['version']
            recorded = store.get('mathematica', store.get('reference', {}).get('mathematica', found))
            if recorded != found:
                raise SystemExit('stored Mathematica timings are from a different kernel version')
            store['mathematica'] = found
        # Visit the low rungs of every family before expensive high rungs.
        for digits in DIGITS:
            for name in names:
                if budget.left <= 0:
                    break
                rows = store['sweeps'].setdefault(name, {'rows': []})['rows']
                slot = next((i for i, row in enumerate(rows) if row['n'] == digits), None)
                if slot is not None:
                    old = rows[slot]
                    unsupported = 'PrecisionNotReached' in old.get('verin_error', '')
                    if (executable is None or old.get('check')
                            or old.get('verin_attempted') and (not args.retry_inconclusive
                                or unsupported and old.get('mathematica'))):
                        continue
                row = measure(name, digits, session, budget, executable,
                              None if slot is None else rows[slot])
                if slot is None:
                    rows.append(row)
                else:
                    rows[slot] = row
                checkpoint()
                print(f'{name}[{digits}] ({budget.used:.1f}/{budget.limit:g} s): {json.dumps(row)}', flush=True)
    checkpoint()
    args.store.with_suffix('.md').write_text(report(store))
    print(f'Used {budget.used:.1f}/{budget.limit:g} seconds of charged measurement time.', flush=True)


if __name__ == '__main__':
    main()
