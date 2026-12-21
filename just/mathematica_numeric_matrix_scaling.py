# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Choose dimensions near one Mathematica second at fixed high precision."""

import argparse
import json
from pathlib import Path

import mathematica_kernel as kernel
from mathematica_numeric_scaling import measure
from mathematica_scaling import CALL_LIMIT, mathematica_points, nearest, report, samples, target, under_cap
from mathematica_scaling_run import Budget, PASS_LIMIT

OPERATIONS = ('determinant', 'linear_solve', 'eigenvalues')
LADDER = (4, 5, 8, 16, 24, 36, 54, 80, 120, 180, 270, 400, 600, 900)


def workload(operation, size, digits):
    # Strictly separated positive Gershgorin intervals, even after rounding:
    # symmetric, dense, well conditioned, with simple and ordered spectrum.
    matrix = [[str(4 * (i + 1)) if i == j else
               f'{1 + (17*min(i, j) + 31*max(i, j) + 3*i*j) % 83}/{89*size + 1}'
               for j in range(size)] for i in range(size)]
    rhs = [f'{i + 1}/{2*i + 3}' for i in range(size)]
    req = {'operation': 'numeric_' + operation, 'matrix': matrix, 'digits': digits}
    if operation == 'linear_solve':
        req['right_side'] = [[v] for v in rhs]
    exact_matrix = '{' + ','.join('{' + ','.join(row) + '}' for row in matrix) + '}'
    setup = 'a = ' + exact_matrix + ';\nb = {' + ','.join(rhs) + '};'
    # On the timed Wolfram side input conversion is included. Verin
    # currently solves the exact input and encloses the answer afterwards.
    def expression(a, b):
        if operation == 'determinant':
            return f'Det[{a}]'
        if operation == 'linear_solve':
            return f'LinearSolve[{a},{b}]'
        return f'Sort[Eigenvalues[{a}]]'

    timed = expression(f'N[a,{digits}]', f'N[b,{digits}]')
    check = (expression(f'N[a,{digits + 35}]', '') if operation == 'eigenvalues'
             else expression('a', 'b'))
    return size, req, 1 if operation == 'determinant' else size, setup, timed, check


def pair_sizes(rows):
    """Try the target first, then largest remaining usable dimensions."""
    n = nearest(rows)
    points = mathematica_points(rows)
    return sorted((row for row in rows if row['n'] in points and points[row['n']] <= CALL_LIMIT
                   and not row.get('verin_attempted')),
                  key=lambda row: (row['n'] != n, -row['n']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--digits', type=int, required=True, choices=(1000, 10000))
    parser.add_argument('--revision', required=True)
    parser.add_argument('--store', type=Path, required=True)
    parser.add_argument('--executable', type=Path)
    parser.add_argument('--reference-store', type=Path)
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--script-kernel', action='store_true', help='use a fresh script-mode kernel per call')
    parser.add_argument('--retry-kernel-errors', action='store_true',
                        help='retry incomplete kernel exchanges, not timed operations that aborted')
    args = parser.parse_args()
    if args.resume and args.reference_store:
        parser.error('choose resume or reference-store, not both')
    if args.retry_kernel_errors and not args.resume:
        parser.error('retry-kernel-errors needs resume')
    if not args.executable and args.reference_store:
        parser.error('reference-store needs an executable')
    if args.store.exists() != args.resume:
        parser.error('resume an existing store or choose an unused path')
    digits = args.digits
    store = {'revision': args.revision, 'digits': digits, 'sweeps': {}, 'scaling_passes': {}}
    budget = Budget(PASS_LIMIT, None)
    source = args.store if args.resume else args.reference_store
    if source is not None:
        previous = json.loads(source.read_text())
        if previous['digits'] != digits:
            parser.error('stored precision does not match')
        if args.resume:
            if previous['revision'] != args.revision:
                parser.error('stored revision does not match')
            store = previous
        else:
            store['mathematica'] = previous['mathematica']
            store['sweeps'] = {name: {'rows': [
                {k: v for k, v in row.items() if k in ('n', 'mathematica', 'mathematica_timeout')}
                | {'check': False}
                for row in data['rows'] if not row.get('mathematica_error')],
                'retried_errors': [row for row in data['rows'] if row.get('mathematica_error')]}
                for name, data in previous['sweeps'].items()}
        budget.used = previous['scaling_passes'].get('numeric-matrix', {}).get('seconds', 0)
    states = {name: 'not visited' for name in OPERATIONS}

    def checkpoint():
        store['scaling_passes']['numeric-matrix'] = {
            'seconds': budget.used, 'cap_seconds': budget.limit, 'families': states,
        }
        path = args.store.with_suffix('.tmp')
        path.write_text(json.dumps(store, indent=2) + '\n')
        path.replace(args.store)

    kernel_session = kernel.ScriptSession if args.script_kernel else kernel.Session
    with kernel_session() as session:
        with budget.sample() as deadline:
            if deadline is None:
                parser.error('measurement budget exhausted')
            version = session.run('verinEmit[<|"version" -> $Version|>];', CALL_LIMIT, deadline=deadline)
        if not version or 'version' not in version[-1]:
            raise SystemExit(f'could not identify Mathematica: {version}')
        found = version[-1]['version']
        if store.setdefault('mathematica', found) != found:
            parser.error('stored timings belong to a different Mathematica version')
        for name in OPERATIONS:
            data = store['sweeps'].setdefault(name, {'rows': []})
            rows = data['rows']
            if args.retry_kernel_errors:
                failed = [row for row in rows if row.get('mathematica_error')]
                if failed:
                    data.setdefault('retried_errors', []).extend(failed)
                    rows[:] = [row for row in rows if not row.get('mathematica_error')]
            while budget.left > 0:
                n, reason = target(rows, LADDER)
                if n is None:
                    states[name] = 'near Mathematica target' if reason.startswith('near target') else reason
                    break
                row = measure(name, digits, session, budget, None, case=workload(name, n, digits))
                rows.append(row)
                print(f'{digits} digits {name}[{n}] {reason}: {row}', flush=True)
                checkpoint()
                error = row.get('mathematica_error')
                seed_failed = not mathematica_points(rows) and (error or row.get('mathematica_timeout'))
                if seed_failed or error not in (None, 'kernel timeout'):
                    states[name] = error or 'seed timed out'
                    break
            if args.executable:
                for old in pair_sizes(rows):
                    if budget.left <= 0:
                        break
                    eligible = [row for row in rows if under_cap(row)]
                    if old['n'] != nearest(rows) and len(samples(eligible, 'instructions')) == 3:
                        break
                    n = old['n']
                    row = measure(name, digits, session, budget, args.executable, old,
                                  case=workload(name, n, digits))
                    rows[rows.index(old)] = row
                    print(f'{digits} digits {name}[{n}] pair: {row}', flush=True)
                    checkpoint()
            states[name] += f'; {sum(bool(row["check"]) for row in rows)} checked pairs'
            checkpoint()
    args.store.with_suffix('.md').write_text(report(store))


if __name__ == '__main__':
    main()
