"""One-second scaling pass: reuse timings, probe only missing sizes."""

import json
import statistics
import time
from contextlib import contextmanager
from datetime import datetime, timezone

import mathematica_kernel as kernel
import mathematica_verin as verin
from mathematica_checks import check_code, stored_check
from mathematica_scaling import CALL_LIMIT, NEAR, mathematica_points, nearest, samples, sized, target, under_cap
from mathematica_sweeps import SCALING_SWEEPS

PASS_LIMIT = 3600.0
STARTUP_LIMIT = 60.0  # Boot once; the time belongs to the pass, not to a size.
# Let the kernel emit its abort marker before the host deadline kills it.
KERNEL_CALL_LIMIT = CALL_LIMIT - 0.25


class Budget:
    """Charge only locked measurement wall time, never the queue or the build."""

    def __init__(self, limit, load, *, allow_gates=False):
        self.limit, self.load, self.used = limit, load, 0.0
        self.checkpoint = None
        self.allow_gates = allow_gates

    @property
    def left(self):
        return self.limit - self.used

    @contextmanager
    def group(self, limit=CALL_LIMIT):
        """Keep the timed sides of a new pair adjacent under one lock."""
        if self.left <= 0:
            yield lambda: (None, False)
            return
        start = None
        try:
            with kernel.measurement(self.load, allow_gates=self.allow_gates):
                start = time.monotonic()
                end = start + self.left

                def deadline():
                    now = time.monotonic()
                    if now >= end:
                        return None, False
                    capped = now + limit <= end
                    return min(now + limit, end), capped

                try:
                    yield deadline
                finally:
                    self.used += time.monotonic() - start
        finally:
            if start is not None and self.checkpoint is not None:
                self.checkpoint()

    @contextmanager
    def sample(self, limit=CALL_LIMIT):
        with self.group(limit) as deadline:
            cutoff, _ = deadline()
            yield cutoff


def next_action(rows, ladder, *, fill=False):
    n = nearest(rows)
    points = mathematica_points(rows)
    near = n is not None and NEAR[0] <= points[n] <= NEAR[1]
    if near:
        row = next(r for r in rows if r['n'] == n)
        if not ((row.get('check') is True and under_cap(row)) or row.get('scaling_verin_timeout')
                or row.get('scaling_target')):
            return n, 'reuse Mathematica timing'
        stop = 'reused stored result' if row.get('check') is True else (
            'near 1 s; Verin timed out' if row.get('scaling_verin_timeout') else 'near 1 s; Verin unverified')
    else:
        probe, stop = target(rows, ladder)
        if probe is not None:
            return probe, stop
    if fill and n is not None:
        # Keep the fit local to the largest usable sizes. Three checked
        # seeds far below the anchor aren't a reason to skip nearer points.
        preceding = sorted((r for r in rows if r['n'] < n and r['n'] in points
                            and points[r['n']] <= CALL_LIMIT), key=lambda r: r['n'], reverse=True)
        for row in preceding[:2]:
            if not ((row.get('check') is True and under_cap(row)) or row.get('scaling_paired')
                    or row.get('scaling_verin_timeout') or row.get('scaling_target')):
                return row['n'], 'reuse Mathematica timing for slope'
    if n is not None and len(samples([r for r in rows if under_cap(r)], 'seconds')) < 3:
        unused = [r['n'] for r in rows if r['n'] != n and r['n'] in points and points[r['n']] <= CALL_LIMIT
                  and not (r.get('verin') or r.get('verin_error') or r.get('scaling_target'))]
        if unused:
            return min(unused, key=lambda size: (size > n, abs(size - n))), 'reuse Mathematica timing for slope'
        if fill:
            # A fast-growing family can enter the band before we have
            # three pairs. Sample lower, untried rungs without replacing
            # the anchor or exceeding its known scale.
            tried = {r['n'] for r in rows}
            smaller = [size for size in ladder if size < n and size not in tried]
            if smaller:
                return max(smaller), 'measure a lower size for slope'
    return None, stop


def measure(n, item, stored, session, budget, *, side_summary, need_pair=False, executable=None, fit_only=False):
    """Probe Mathematica before deciding whether a Verin run is needed."""
    with budget.group() as deadline:
        return _measure(n, item, stored, session, deadline, side_summary, need_pair, executable, fit_only)


def _measure(n, item, stored, session, deadline, side_summary, need_pair, executable, fit_only):
    def exchange(deadline, code):
        if deadline is None:
            return {'error': 'measurement budget exhausted'}
        return (session.run(code, CALL_LIMIT, deadline=deadline) or [{'error': 'no output'}])[-1]

    row = {'n': n, 'check': False, 'verin': {}, 'mathematica': {}}
    if stored is None:
        out = exchange(
            deadline()[0],
            f'{item["setup"]}\n'
            f'{{samples, r}} = verinMeasure[{item["body"]},1,0,{KERNEL_CALL_LIMIT},1];\n'
            'verinEmit[<|"samples" -> samples|>];'
        )
        if 'error' in out:
            row['mathematica_error'] = out['error']
            return row
        samples = out['samples']
        if not samples or any(s.get('aborted') for s in samples):
            row['mathematica_timeout'] = CALL_LIMIT
            return row
        row['mathematica'] = side_summary(samples, 'seconds')
        if row['mathematica']['seconds'] < NEAR[0] and not need_pair:
            return row
        if row['mathematica']['seconds'] >= NEAR[0]:
            row['scaling_target'] = True
    else:
        row['mathematica'] = stored['mathematica']
        if not fit_only:
            row['scaling_target'] = True
        row['mathematica_run'] = stored.get('mathematica_run') or stored.get('run')

    row['scaling_paired'] = True
    cutoff, full_call = deadline()
    if cutoff is None:
        row['verin_error'] = 'measurement budget exhausted'
        return row
    timeout = cutoff - time.monotonic()
    if timeout <= 0:
        row['verin_error'] = 'measurement budget exhausted'
        return row
    kwargs = {'executable': executable} if executable is not None else {}
    reply = verin.run(dict(item['verin'], repeats=1, warm_up=False), timeout=timeout, **kwargs)
    if reply.get('error'):
        row['verin_error'] = str(reply['error'])[:300]
        if full_call and row['verin_error'].startswith('timeout after'):
            row['scaling_verin_timeout'] = CALL_LIMIT
        return row
    floor = reply['floor_instructions']
    counts = [x for x in floor if x is not None]
    overhead = statistics.median(counts) if counts else None
    row['verin'] = side_summary([
        {'instructions': max(0, ins - overhead) if ins is not None and overhead is not None else None,
         'seconds': wall / 1e9}
        for ins, wall in zip(reply['instructions'], reply['wall_nanoseconds'], strict=True)
    ], 'seconds')
    witness = ''
    proof = None
    if stored is not None:
        # Prefer a mathematical check of the returned value to repeating a
        # measured operation. The recorded Mathematica timing stays intact.
        try:
            independent = stored_check(item['check'], item, reply)
        except (ValueError, KeyError, IndexError) as error:
            row['check_detail'] = f'cannot translate Verin result: {error}'
            return row
        if independent is None:
            witness = f'{item["setup"]}\nr = TimeConstrained[{item["body"]},{CALL_LIMIT},$Aborted];\n'
        else:
            setup, proof = independent
            witness = f'{setup}\n'
    if proof is None:
        proof = check_code(item['check'], item, reply)
    out = exchange(deadline()[0], witness + proof + '\nverinEmit[<|"ok" -> TrueQ[ok], "detail" -> detail|>];')
    row['check'] = out.get('ok') is True
    row['check_detail'] = out.get('detail', out.get('error', 'no check result'))
    return row


def run(options, *, load_store, store_point, save_pass, run_record, side_summary, budget=PASS_LIMIT):
    store = load_store()
    rows = {name: sweep['rows'] for name, sweep in store.get('sweeps', {}).items()}
    names = [n for n in SCALING_SWEEPS if sized(n) and (not options.only or any(o in n for o in options.only))]
    clock = Budget(budget, None if options.no_wait else options.load, allow_gates=options.allow_gates)
    record = None
    if options.resume:
        runs = store.get('scaling_passes', {})
        if not runs:
            raise SystemExit('no scaling pass to resume in this store')
        run_key = max(runs)
        previous = runs[run_key]
        clock.used = previous['seconds']
        clock.limit = min(budget, previous['cap_seconds'])
        status = previous['families'].copy()
    else:
        run_key = 'scaling-' + datetime.now(timezone.utc).strftime('%Y-%m-%dT%H%M%S.%fZ')
        status = dict.fromkeys(names, 'not visited')

    def checkpoint():
        save_pass(run_key, {'seconds': clock.used, 'cap_seconds': clock.limit, 'families': status})

    clock.checkpoint = checkpoint
    checkpoint()
    with kernel.Session() as session:
        for name in names:
            pending = ('not visited', 'probe at ', 'budget reached', 'Mathematica probe did not complete')
            if options.resume and not status.get(name, 'not visited').startswith(pending):
                continue
            if clock.left <= 0:
                break
            make, sizes, title = SCALING_SWEEPS[name]
            family = rows.get(name, [])
            while clock.left > 0:
                n, reason = next_action(family, sizes, fill=True)
                if n is None:
                    status[name] = reason
                    break
                if record is None:
                    # Do not hold the measurement lock during a Rust build.
                    kernel.wait_until_quiet(allow_gates=clock.allow_gates)
                    if not options.prebuilt and not options.executable:
                        verin.build()
                    record = run_record('version unavailable')
                    record['allow_gates'] = clock.allow_gates
                    if options.executable:
                        record['verin_commit'] = options.revision
                    with clock.sample(STARTUP_LIMIT) as cutoff:
                        version = session.run('verinEmit[<|"version" -> $Version|>];', CALL_LIMIT, deadline=cutoff)
                        if not version or not version[-1].get('version'):
                            raise SystemExit(f'kernel did not initialize; resume the same pass: {version}')
                        record['mathematica'] = version[-1]['version']
                    if clock.left <= 0:
                        status[name] = 'budget reached before first probe'
                        break
                old = next((r for r in family if r['n'] == n), None)
                item = make(n)
                need_pair = (reason.endswith('for slope') or n == sizes[-1]
                             or len(samples([r for r in family if under_cap(r)], 'seconds')) < 3)
                row = measure(n, item, old, session, clock, side_summary=side_summary, need_pair=need_pair,
                              executable=options.executable, fit_only=reason.endswith('for slope'))
                error = row.get('mathematica_error', '')
                if error.startswith('kernel startup') or error == 'kernel suspended':
                    raise SystemExit(f'{error}; resume the same pass')
                error = row.get('check_detail', '')
                if isinstance(error, str) and (error == 'kernel suspended' or error.startswith('kernel startup')):
                    # The measured Mathematica value is reusable, but this
                    # did not establish a pair. Resume the interrupted row.
                    row.pop('scaling_paired', None)
                    row.pop('scaling_target', None)
                    store_point(name, title, row, run_key, record)
                    raise SystemExit(f'{error} during verification; resume the same pass')
                row['mathematica_run'] = row.get('mathematica_run') or run_key
                store_point(name, title, row, run_key, record)
                family = [r for r in family if r['n'] != n] + [row]
                status[name] = f'probe at {n}'
                print(f'{name}[{n}] ({reason}, {clock.used:.1f}/{clock.limit:g} s): {json.dumps(row)}', flush=True)
                capped = row.get('mathematica_timeout') or row.get('mathematica_error') == 'kernel timeout'
                if capped and clock.left > 0 and next_action(family, sizes, fill=True)[0] is not None:
                    checkpoint()
                    continue
                if capped or row.get('mathematica_error'):
                    status[name] = ('budget reached during probe' if clock.left <= 0
                                    else 'Mathematica probe did not complete')
                    break
                checkpoint()
            checkpoint()
    checkpoint()
    print(f'Scaling pass used {clock.used:.1f}/{clock.limit:g} s of measurement wall time.', flush=True)
    for name, reason in status.items():
        print(f'  {name}: {reason}', flush=True)
