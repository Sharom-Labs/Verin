"""Fixed real-source inputs for the scalar simplify quality panel."""

import ast
import json
import re
from pathlib import Path

from mathematica_verin import CONSTANTS, to_wolfram

ROOT = Path(__file__).resolve().parents[1] / 'benchmarks/mathematica'

# Special-function, matrix and calculus work is outside this panel. A captured
# scalar subexpression can come from a broader test without running that test.
EXCLUDED = re.compile(r'\b(?:gamma|factorial|erf|error_function|bessel_\w+|'
                      r'matrix|Matrix|integrate|Integral|derivative_of)\s*\(')
FAMILIES = {
    'hyperbolic': r'\b(?:sinh|cosh|tanh|coth|sech|csch)\s*\(',
    'trigonometric': r'\b(?:sin|cos|tan|cot|sec|csc|arcsin|arccos|arctan|haversine|versine)\s*\(',
    'log-exp': r'\b(?:log|exp)\s*\(',
    'radical': r'\bsqrt\s*\(|\*\*\s*\(?\s*\(?\s*1\s*/\s*2\b',
    'complex': r'\b(?:I|conjugate|real_part|imaginary_part)\b',
    'piecewise': r'\b(?:Piecewise|piecewise)\s*\(',
}


def load(name):
    return json.loads((ROOT / f'{name}.json').read_text(encoding='utf-8'))


def symbol_names(text):
    nodes = list(ast.walk(ast.parse(text, mode='eval')))
    heads = {n.func.id for n in nodes if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)}
    return sorted({n.id for n in nodes if isinstance(n, ast.Name)} - heads - CONSTANTS.keys())


def panel():
    seen = set()
    sources = (('textbook-and-verin', load('simplify-textbook')),
               ('stored-tests', load('simplify')['cases']),
               ('captured-corpus', load('real-simplify')['cases']))
    for origin, cases in sources:
        for fixture in cases:
            text = fixture['expression']
            if EXCLUDED.search(text):
                continue
            case = dict(fixture, origin=origin)
            case['functions'] = fixture.get('functions', [])
            case['domains'] = (fixture['domains'] if 'domains' in fixture else
                               {x: 'Complexes' for x in symbol_names(text)})
            # Captured Verin syntax also accepts a single `=` in relations.
            relation_text = re.sub(r'(?<![<>=!])=(?!=)', '==', text) if origin == 'captured-corpus' else text
            key = (ast.dump(ast.parse(relation_text, mode='eval')), tuple(sorted(case['domains'].items())))
            if key in seen:
                continue
            seen.add(key)
            case['source'] = fixture.get('source') or fixture['site']
            if 'wolfram' not in case:
                case['wolfram'] = to_wolfram(text)
            tags = {tag for tag, pattern in FAMILIES.items() if re.search(pattern, text)}
            tags.update('trigonometric' if f == 'trig' else f for f in fixture.get('families', []))
            if ('/' in text or '**(-' in text) and not tags:
                tags.add('rational')
            if any(d != 'Complexes' for d in case['domains'].values()):
                tags.add('assumptions')
            case['families'] = sorted(tags or {'algebraic'})
            yield case
