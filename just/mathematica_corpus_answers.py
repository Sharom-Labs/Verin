"""Translate evaluated code-form answers without executing them.

Keep incomplete computations, conditional answers, and unsupported syntax
separate. The emitted heads and operators are private constants, not names
chosen by either input. Only the restricted indexed-root helper is callable.
"""

import ast
import re

from mathematica_checks import _INDEXED_ROOT, _SUPERSCRIPTS, _finite_set
from mathematica_corpus_syntax import CONSTANTS, FUNCTIONS, UnsupportedSyntax, parse, validate, variable, wolfram
from mathematica_verin import CONSTANTS as ENGINE_CONSTANTS, NAMES


class IncompleteAnswer(ValueError):
    pass


class ConditionalAnswer(ValueError):
    pass


CALLS = {key: value for key, value in NAMES.items() if value in FUNCTIONS}
CALLS.update({'Matrix': 'List', 'matrix': 'List', 'Vector': 'List', 'Integer': 'Identity', 'Tuple': 'List',
              'FiniteSet': 'List', 'conjugate': 'Conjugate', 'real_part': 'Re',
              'imaginary_part': 'Im', 'phase': 'Arg', 'lambert_w': 'ProductLog',
              'complementary_error_function': 'Erfc', 'imaginary_error_function': 'Erfi'})
METHODS = {'conjugate': 'Conjugate', 'real_part': 'Re', 'imaginary_part': 'Im',
           'sign': 'Sign', 'phase': 'Arg', 'equal_to': 'Equal', 'not_equal_to': 'Unequal',
           'less_than': 'Less', 'greater_than': 'Greater', 'less_than_or_equal_to': 'LessEqual',
           'greater_than_or_equal_to': 'GreaterEqual', 'element_of': 'Element'}
BINOPS = {ast.Add: '+', ast.Sub: '-', ast.Mult: '*', ast.Div: '/', ast.Pow: '^',
          ast.BitAnd: '&&', ast.BitOr: '||'}
PENDING = {'integral', 'sum', 'product', 'limit', 'solve', 'derivative', 'series',
           'series_expansion', 'refine', 'null_space'}
SETS = {'PositiveReals': '>', 'NonnegativeReals': '>=', 'NonpositiveReals': '<=',
        'NegativeReals': '<', 'NonzeroReals': '!='}


def _project_points(expr, arity, keep):
    """Project a complete finite tuple set onto its first `keep` coordinates."""
    if not 0 < keep < arity:
        raise ValueError('projection needs a proper, nonempty subset of coordinates')
    points = []
    for point in expr.args:
        if isinstance(point, ast.Tuple):
            values = point.elts
        elif (isinstance(point, ast.Call) and isinstance(point.func, ast.Name)
              and point.func.id == 'Tuple' and not point.keywords):
            values = point.args
        else:
            raise IncompleteAnswer('projection requires full solution tuples')
        if len(values) != arity:
            raise IncompleteAnswer('projection requires full solution tuples')
        # Validate every coordinate, including discarded ones: a residual
        # computation or guarded value is not a proved lift of the projection.
        rendered = [render(value, 0) for value in values]
        points.append(rendered[0] if keep == 1 else '{' + ','.join(rendered[:keep]) + '}')
    return '{' + ','.join(dict.fromkeys(points)) + '}'


def engine_answer(text, *, solve=False, projection=None):
    """Return (WL value, WL top-level conditions); reject embedded guards."""
    if solve:
        try:
            text = _finite_set(text)
        except ValueError as e:
            raise IncompleteAnswer(str(e)) from e
    try:
        expr = ast.parse(text, mode='eval').body
    except (SyntaxError, RecursionError) as e:
        raise UnsupportedSyntax('malformed Verin code-form answer') from e
    if projection is not None:
        if not solve or expr.keywords:
            raise IncompleteAnswer('projection requires a complete finite solution set')
        return _project_points(expr, *projection), []
    guards = []

    expr, top_guards = strip(expr)
    guards.extend(top_guards)
    if isinstance(expr, ast.List):
        for index, item in enumerate(expr.elts):
            expr.elts[index], item_guards = strip(item)
            guards.extend(item_guards)
    return render(expr, 0), list(dict.fromkeys(guards))


def strip(item):
    guards = []
    while (isinstance(item, ast.Call) and isinstance(item.func, ast.Attribute)
           and item.func.attr == 'assume'):
        if len(item.args) != 1 or item.keywords:
            raise UnsupportedSyntax('invalid Verin guard')
        guards.append(render(item.args[0], 0))
        item = item.func.value
    return item, guards


def system(head, args):
    return f'System`{head}[{",".join(args)}]'


def render(node, depth):
    if depth > 64:
        raise UnsupportedSyntax('Verin answer too deeply nested')
    child = lambda item: render(item, depth + 1)
    if isinstance(node, ast.Name):
        name = ENGINE_CONSTANTS.get(node.id, node.id)
        if name in CONSTANTS:
            return 'System`' + name
        if name in SETS:
            # Mathematica's standard sign domains are represented by
            # inequalities in Element below, not external set definitions.
            raise UnsupportedSyntax('sign domain outside membership')
        if re.fullmatch(r'vc(?:[0-9a-f]{2})+', name):
            return 'Global`' + name
        if re.fullmatch(r'_\d+', name):
            return 'Global`verinFresh' + name[1:]
        if re.fullmatch(r'[A-Za-z][A-Za-z0-9]*', name):
            return 'Global`' + variable(name)
    if isinstance(node, ast.Constant):
        if type(node.value) is int:
            return str(node.value)
        if type(node.value) is bool:
            return 'System`True' if node.value else 'System`False'
    if (isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name)
            and node.value.id == 'Condition' and node.attr in {'true', 'false'}):
        return 'System`' + node.attr.capitalize()
    if isinstance(node, (ast.Tuple, ast.List)):
        return '{' + ','.join(map(child, node.elts)) + '}'
    if isinstance(node, ast.BinOp) and type(node.op) in BINOPS:
        return f'({child(node.left)}{BINOPS[type(node.op)]}{child(node.right)})'
    if isinstance(node, ast.UnaryOp):
        op = {ast.UAdd: '+', ast.USub: '-', ast.Invert: '!'}.get(type(node.op))
        if op:
            return f'({op}{child(node.operand)})'
    if isinstance(node, ast.Call):
        if isinstance(node.func, ast.Attribute):
            if isinstance(node.func.value, ast.Name) and node.func.value.id == 'Expression' and node.func.attr == 'parse':
                return parsed_expression(node)
            if node.func.attr == 'assume':
                raise ConditionalAnswer('embedded guarded value')
            if node.func.attr in METHODS and not node.keywords:
                receiver = child(node.func.value)
                if (node.func.attr == 'element_of' and len(node.args) == 1
                        and isinstance(node.args[0], ast.Name) and node.args[0].id in SETS):
                    op = SETS[node.args[0].id]
                    return f'(System`Element[{receiver},System`Reals]&&({receiver}{op}0))'
                return system(METHODS[node.func.attr], [receiver, *map(child, node.args)])
        elif isinstance(node.func, ast.Name):
            name = node.func.id
            if name in PENDING:
                raise IncompleteAnswer(f'unevaluated {name}')
            if name == 'Matrix' and len(node.args) == 1 and not node.keywords:
                return child(node.args[0])
            if name == 'Piecewise' and len(node.keywords) <= 1:
                if not all(isinstance(arg, (ast.Tuple, ast.List)) and len(arg.elts) == 2 for arg in node.args):
                    raise UnsupportedSyntax('invalid Verin case split')
                if not node.keywords:
                    # An omitted Verin default is undefined, not Wolfram's 0.
                    raise ConditionalAnswer('piecewise result with no otherwise value')
                if node.keywords[0].arg != 'otherwise':
                    raise UnsupportedSyntax('unknown Verin case-split option')
                pieces = []
                for pair in node.args:
                    value, condition = pair.elts
                    condition = child(condition)
                    value, guards = strip(value)
                    if any(guard != condition for guard in guards):
                        raise ConditionalAnswer('piecewise branch has additional guards')
                    pieces.append('{' + child(value) + ',' + condition + '}')
                return system('Piecewise', ['{' + ','.join(pieces) + '}', child(node.keywords[0].value)])
            if name in CALLS and not node.keywords:
                return system(CALLS[name], list(map(child, node.args)))
    raise UnsupportedSyntax(f'unsupported Verin code-form node: {type(node).__name__}')


def parsed_expression(node):
    # The printer's exact algebraic number syntax is an internal, restricted
    # polynomial grammar. Do not interpret arbitrary Expression.parse text.
    if len(node.args) == 1 and not node.keywords and isinstance(node.args[0], ast.Constant):
        text = node.args[0].value
        if isinstance(text, str):
            match = _INDEXED_ROOT.fullmatch(f'Expression.parse("{text}")')
            if match:
                exponents = str.maketrans(_SUPERSCRIPTS, '0123456789')
                poly = re.sub(f'[{_SUPERSCRIPTS}]+', lambda m: '^' + m[0].translate(exponents), match[1])
                poly = poly.replace('·', '*').replace('−', '-').replace('t', '#1')
                root = validate(parse(f'Root[{poly}&,1]', answer=True), answer=True)
                body = wolfram(root.args[0]).replace('#1', 'Global`verinRootVariable')
                return f'Global`verinIndexedRoot[{body},{int(match[2])}]'
            for head in PENDING:
                if text.startswith(head + '('):
                    raise IncompleteAnswer(f'unevaluated {head}')
    raise UnsupportedSyntax('unrecognized parsed Verin value')
