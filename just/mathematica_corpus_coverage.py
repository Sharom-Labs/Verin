"""Count unsupported Wolfram forms without printing or copying snippets."""

from collections import Counter, defaultdict

from mathematica_corpus_syntax import UnsupportedSyntax, candidate
from mathematica_corpus_translate import UnsupportedOperation, translate


def identity(row):
    if 'post_id' in row:
        return row['post_id'], row['block']
    return row['source_kind'], row['case_id']


def form(expr):
    """Describe input conventions, not variable names or literal data."""
    args = expr.args
    if expr.name in {'Simplify', 'FullSimplify', 'Refine'}:
        return 'with assumptions/options' if len(args) > 1 else 'one expression'
    if expr.name in {'DSolve', 'NSolve', 'Solve', 'Reduce'} and len(args) >= 2:
        prefix = 'system' if args[0].name == 'List' else 'one relation'
        domain = args[2].name if len(args) == 3 and args[2].name in {'Reals', 'Complexes', 'Integers'} else None
        return prefix + (f'; {domain}' if domain else '; options/domain' if len(args) > 2 else '')
    if expr.name in {'Limit', 'Series', 'Sum', 'Product', 'D', 'Integrate'} and len(args) >= 2:
        if expr.name == 'Limit':
            if len(args) > 2:
                return 'explicit direction/options'
            return 'at infinity' if args[1].kind == 'infix' and any(
                node.name == 'Infinity' or node.kind == 'prefix' and node.args[0].name == 'Infinity'
                for node in args[1].args[1:]) else 'finite point, default direction'
        if len(args) > 2:
            return 'multiple specifications/options'
        if args[1].name == 'List':
            if expr.name == 'D':
                return 'derivative order/variable list'
            if expr.name == 'Series':
                return 'expansion point and order'
            return 'explicit range'
        return 'single variable'
    if args and args[0].name == 'List' and args[0].args and all(row.name == 'List' for row in args[0].args):
        stack = list(args[0].args)
        symbolic = False
        while stack:
            node = stack.pop()
            symbolic |= node.kind == 'symbol'
            stack.extend(node.args)
        return 'symbolic matrix' if symbolic else 'explicit matrix'
    return 'one expression' if len(args) == 1 else 'multiple arguments/options'


def rank_coverage(snippets, results, usage=(), *, references=()):
    """Rank by eligible snippet demand, keeping unmeasured cases separate.

    Translator preflight may identify a missing operation/form before Wolfram
    runs. It is not counted as a completed reference or comparison.
    """
    def key(row):
        return (*identity(row), row.get('digest'))

    observed = {key(row): row for row in results}
    reference_status = {row['digest']: row.get('status', 'kernel-error') for row in references}
    forms = defaultdict(Counter)
    heads = defaultdict(Counter)
    by_usage = {item['function']: item['posts'] for item in usage}
    for row in snippets:
        expr = candidate(row['source'])
        result = observed.get(key(row))
        group = forms[(expr.name, form(expr))]
        head = heads[expr.name]

        def mark(key):
            group[key] += 1
            head[key] += 1

        mark('snippets')
        status = reference_status.get(row.get('digest'))
        if status is not None:
            mark('reference_' + status.replace('-', '_'))
        unsupported_input = False
        try:
            translate(expr)
        except UnsupportedOperation:
            unsupported_input = True
            mark('unsupported_preflight')
        except UnsupportedSyntax:
            mark('translation_failed_preflight')
        missing_ref = bool(result and result.get('reason', '').startswith(
            ('Wolfram reference:', 'no completed Wolfram')))
        if result and result['status'] == 'unsupported' and not missing_ref:
            mark('unsupported_with_reference')
        if unsupported_input or result and result['status'] == 'unsupported' and not missing_ref:
            mark('known_unsupported')
        if not result:
            mark('not_compared')
        else:
            mark(result['status'].replace('-', '_'))
            if missing_ref:
                mark('no_wolfram_reference')
    return [
        dict(function=name, usage_posts=by_usage.get(name), counts=dict(counts),
             forms=[dict(form=label, **tally) for (_, label), tally in sorted(
                 ((key, tally) for key, tally in forms.items() if key[0] == name),
                 key=lambda entry: (-entry[1]['known_unsupported'], -entry[1]['snippets'], entry[0][1]))])
        for name, counts in sorted(heads.items(), key=lambda entry: (-entry[1]['known_unsupported'], -entry[1]['snippets'], entry[0]))
    ]
