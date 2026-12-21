"""Local Rubi fixtures and The Stack Wolfram Language file snapshots."""

import gzip
from hashlib import sha256
import json
import re

from mathematica_corpus_syntax import FUNCTIONS, UnsupportedSyntax, candidate, strip_comments, wolfram

# These names are part of the Integration test fixture interchange format.
MATHJSON_HEADS = {head: head for head in FUNCTIONS}
MATHJSON_HEADS.update(Add='Plus', Multiply='Times', Square='Power', Divide='Rational',
                     Ln='Log', Negate='Negate', Cotangent='Cot', Asin='ArcSin',
                     Acos='ArcCos', Atan='ArcTan', Asinh='ArcSinh', Acosh='ArcCosh',
                     Atanh='ArcTanh')
NAME = re.compile(r'[A-Za-z][A-Za-z0-9]*\Z')
MAX_FILE_BYTES = 1024 * 1024


def rubi_expression(value):
    if type(value) is int:
        return str(value)
    if isinstance(value, str) and NAME.fullmatch(value):
        return {'ImaginaryI': 'I'}.get(value, value)
    if not isinstance(value, list) or not value or not isinstance(value[0], str):
        raise UnsupportedSyntax('unsupported Rubi fixture expression')
    original, *args = value
    head = MATHJSON_HEADS.get(original)
    if head is None:
        raise UnsupportedSyntax('unsupported Rubi fixture head')
    parts = [rubi_expression(arg) for arg in args]
    if original == 'Square' and len(parts) == 1:
        return f'({parts[0]})^2'
    if original == 'Divide' and len(parts) == 2:
        return f'({parts[0]})/({parts[1]})'
    if original == 'Negate' and len(parts) == 1:
        return f'-({parts[0]})'
    return head + '[' + ','.join(parts) + ']'


def source_row(kind, identifier, source):
    expr = candidate(source)
    return {'source_kind': kind, 'case_id': identifier, 'head': expr.name,
            'digest': sha256(wolfram(expr).encode()).hexdigest(), 'source': source}


def rubi_cases(root):
    """Read Rubi's converted test cases, never its rewrite rules as programs."""
    for path in sorted(root.rglob('*.json')):
        fixture = json.loads(path.read_text(encoding='utf-8'))
        if not isinstance(fixture, dict):
            continue
        for record in fixture.get('tests', ()):
            if not isinstance(record, dict) or 'expression' not in record or 'id' not in record:
                continue
            try:
                var = record.get('variable')
                if not isinstance(var, str) or not NAME.fullmatch(var):
                    raise UnsupportedSyntax('invalid integration variable')
                source = f'Integrate[{rubi_expression(record["expression"])},{var}]'
                result = source_row('rubi', f'{path.relative_to(root).as_posix()}#{record["id"]}', source)
            except (UnsupportedSyntax, RecursionError):
                continue
            # Kept as original fixture data locally, not assumed to be the
            # Wolfram result or interpreted as Wolfram program text.
            if 'expected_result' in record:
                result['fixture_answer'] = record['expected_result']
            yield result


def wolfram_file(path):
    return path.lower().endswith(('.wl', '.wls', '.m'))


def stack_files(root):
    """Read local shard records with provenance or a prepared .wl/.wls tree.

    A raw .m tree is not auto-detected: .m is also MATLAB/Objective-C. In a
    language-selected shard a .m file is accepted alongside .wl and .wls.
    """
    for path in sorted(root.rglob('*')):
        if not path.is_file():
            continue
        if path.name.endswith(('.jsonl', '.jsonl.gz')):
            opener = gzip.open if path.suffix == '.gz' else open
            with opener(path, 'rt', encoding='utf-8') as stream:
                for text in stream:
                    row = json.loads(text)
                    if not isinstance(row, dict):
                        continue
                    name = row.get('path') or row.get('max_stars_repo_path') or ''
                    language = str(row.get('lang', row.get('language', ''))).lower()
                    if not isinstance(name, str) or not wolfram_file(name):
                        continue
                    if language not in {'mathematica', 'wolfram', 'wolfram language'} and not (
                            not language and name.lower().endswith(('.wl', '.wls'))):
                        continue
                    repo = row.get('repo_name') or row.get('max_stars_repo_name')
                    source = row.get('content')
                    if repo and isinstance(source, str) and len(source) <= MAX_FILE_BYTES:
                        blob = row.get('blob_id') or row.get('hexsha') or sha256(source.encode()).hexdigest()
                        yield f'{repo}/{name}@{blob}', source
        elif path.suffix.lower() in {'.wl', '.wls'} and path.stat().st_size <= MAX_FILE_BYTES:
            yield path.relative_to(root).as_posix(), path.read_text(encoding='utf-8', errors='replace')


def independent_calls(source):
    """Split explicit top-level semicolons only if every call is standalone."""
    if any(char in source for char in ('"', '`', '%')):
        raise UnsupportedSyntax('file uses strings, external contexts or notebook history')
    source = strip_comments(source)
    depth = 0
    start = 0
    parts = []
    for index, char in enumerate(source):
        if char in '([{':
            depth += 1
        elif char in ')]}':
            depth -= 1
        elif char == ';' and depth == 0:
            parts.append(source[start:index].strip())
            start = index + 1
    if source[start:].strip():
        parts.append(source[start:].strip())
    return parts


def stack_cases(root):
    """Accept pure file sequences, not calls that may rely on package state."""
    for identifier, source in stack_files(root):
        try:
            accepted = [source_row('the-stack', f'{identifier}#{index}', piece)
                        for index, piece in enumerate(independent_calls(source), start=1)]
        except (UnsupportedSyntax, RecursionError):
            continue
        yield from accepted
