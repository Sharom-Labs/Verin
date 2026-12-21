"""Translate an explicit subset of Wolfram expressions to sweep requests."""

from mathematica_corpus_syntax import CONSTANTS as WOLFRAM_CONSTANTS, FUNCTIONS as WOLFRAM_FUNCTIONS
from mathematica_corpus_syntax import OPERATIONS, UnsupportedSyntax, variable

SCALAR = {
    'Expand': 'expand', 'Factor': 'factor', 'Simplify': 'simplify',
    'FullSimplify': 'simplify', 'Refine': 'refine', 'Together': 'together', 'Cancel': 'cancel',
}
MATRIX = {'Det': 'determinant', 'Inverse': 'inverse', 'MatrixRank': 'matrix_rank',
          'Eigenvalues': 'matrix_spectrum', 'NullSpace': 'null_space',
          'LinearSolve': 'linear_solve', 'CharacteristicPolynomial': 'characteristic_polynomial'}
FUNCTIONS = {name: name.lower() for name in 'Sin Cos Tan Cot Sec Csc Sinh Cosh Tanh Exp Log Sqrt Abs Gamma Factorial Conjugate Sign'.split()}
FUNCTIONS.update({'ArcSin': 'arcsin', 'ArcCos': 'arccos', 'ArcTan': 'arctan',
                  'Re': 'real_part', 'Im': 'imaginary_part', 'Erf': 'error_function',
                  'Erfc': 'complementary_error_function'})
CONSTANTS = {'Pi': 'pi', 'I': 'I', 'E': 'E', 'Infinity': 'infinity'}


class UnsupportedOperation(ValueError):
    pass


def scalar(node, recurse=None):
    if recurse is None:
        recurse = scalar
    if node.kind == 'integer':
        return node.name
    if node.kind == 'symbol':
        if node.name in WOLFRAM_CONSTANTS and node.name not in CONSTANTS:
            raise UnsupportedSyntax('unsupported scalar constant')
        return CONSTANTS.get(node.name, variable(node.name))
    if node.kind == 'prefix':
        return f'(-{recurse(node.args[0])})'
    if node.kind == 'infix' and node.name in '+-*/^':
        left, right = map(recurse, node.args)
        return f'({left}{node.name}{right})'
    if node.kind == 'call' and node.name in FUNCTIONS and len(node.args) == 1:
        return f'{FUNCTIONS[node.name]}({recurse(node.args[0])})'
    if node.kind == 'call' and node.name == 'Binomial' and len(node.args) == 2:
        upper, lower = node.args
        if lower.kind == 'integer' and (count := int(lower.name)) <= 16:
            if count == 0:
                return '1'
            value = recurse(upper)
            return '(' + '*'.join(f'(({value}-{i})/{i+1})' for i in range(count)) + ')'
    if node.kind == 'call' and node.name == 'Log' and len(node.args) == 2:
        base, value = map(recurse, node.args)
        return f'(log({value})/log({base}))'
    if node.kind == 'call' and node.name == 'BesselJ' and len(node.args) == 2:
        return 'bessel_j(' + ','.join(map(recurse, node.args)) + ')'
    if node.kind == 'call' and node.name in {'Power', 'Rational'} and len(node.args) == 2:
        left, right = map(recurse, node.args)
        return f'({left}{"^" if node.name == "Power" else "/"}{right})'
    if node.kind == 'call' and node.name in {'Plus', 'Times'} and node.args:
        return '(' + ('+' if node.name == 'Plus' else '*').join(map(recurse, node.args)) + ')'
    if node.kind == 'call' and node.name in WOLFRAM_FUNCTIONS | OPERATIONS:
        raise UnsupportedSyntax(f'no scalar mapping for {node.name} with {len(node.args)} arguments')
    raise UnsupportedSyntax('expression syntax not translated')


def list_args(node):
    if node.kind != 'call' or node.name != 'List':
        raise UnsupportedOperation('requires an explicit list')
    return node.args


def symbol(node):
    if node.kind != 'symbol' or node.name in WOLFRAM_CONSTANTS:
        raise UnsupportedOperation('requires a symbolic variable')
    return variable(node.name)


def matrix_rows(node, *, allow_vector=False, element=scalar):
    parts = list_args(node)
    rows = ([(item,) for item in parts] if allow_vector and all(item.name != 'List' for item in parts)
            else [list_args(item) for item in parts])
    if not rows or not rows[0] or any(len(row) != len(rows[0]) for row in rows):
        raise UnsupportedOperation('requires a nonempty rectangular matrix')
    return [list(map(element, row)) for row in rows]


RELATION = dict(zip('Equal Unequal Less Greater LessEqual GreaterEqual Element'.split(),
                    ('==', '!=', '<', '>', '<=', '>=', '∈')))


def is_condition(node):
    return node.name in {*RELATION, *RELATION.values(), 'And', '&&', 'Or', '||',
                         'Not', 'True', 'False'}


def condition(node, scalar=scalar):
    if node.kind == 'symbol' and node.name in {'True', 'False'}:
        return node.name.lower()
    if node.name == 'List' or node.name in ('And', '&&', 'Or', '||'):
        if not node.args:
            raise UnsupportedOperation('requires nonempty assumptions')
        return '(' + (' ∨ ' if node.name in ('Or', '||') else ' ∧ ').join(condition(arg, scalar) for arg in node.args) + ')'
    if node.name == 'Not' and len(node.args) == 1:
        return f'¬({condition(node.args[0], scalar)})'
    op = RELATION.get(node.name, node.name)
    if op in RELATION.values() and len(node.args) == 2:
        left, right = node.args
        if op == '∈':
            if right.kind != 'symbol' or right.name not in {'Reals', 'Integers', 'Rationals', 'Complexes'}:
                raise UnsupportedOperation('unsupported membership domain')
            return f'({scalar(left)} ∈ {right.name})'
        # The native parser takes '=' for equality, not Wolfram's '=='.
        return f'({scalar(left)} {"=" if op == "==" else op} {scalar(right)})'
    raise UnsupportedOperation('unsupported assumption form')


def _equation_side(node, scalar):
    """Lower scalar expressions and explicit, flat vector arithmetic."""
    if node.kind == 'call' and node.name == 'List':
        if not node.args:
            raise UnsupportedOperation('vector equations require nonempty vectors')
        return tuple(map(scalar, node.args))
    if node.kind == 'prefix':
        value = _equation_side(node.args[0], scalar)
        return f'(-{value})' if isinstance(value, str) else tuple(f'(-{item})' for item in value)
    if node.kind == 'infix' and node.name in '+-*/':
        left, right = (_equation_side(arg, scalar) for arg in node.args)
        op = node.name
        left_scalar, right_scalar = isinstance(left, str), isinstance(right, str)
        if left_scalar and right_scalar:
            return f'({left}{op}{right})'
        if op in '+-' and not left_scalar and not right_scalar and len(left) == len(right):
            return tuple(f'({a}{op}{b})' for a, b in zip(left, right))
        if op == '*' and left_scalar:
            return tuple(f'({left}*{b})' for b in right)
        if op in '*/' and right_scalar:
            return tuple(f'({a}{op}{right})' for a in left)
        raise UnsupportedOperation('unsupported arithmetic on explicit vectors')
    return scalar(node)


def _equation_differences(node, scalar):
    """Turn a conjunction of scalar or vector equalities into scalar residuals."""
    if node.name in {'List', 'And', '&&'} and node.args:
        for child in node.args:
            yield from _equation_differences(child, scalar)
        return
    if node.name not in {'==', 'Equal'} or len(node.args) != 2:
        raise UnsupportedOperation('requires a conjunction of explicit equations')
    left, right = (_equation_side(arg, scalar) for arg in node.args)
    if isinstance(left, str) and isinstance(right, str):
        yield f'({left}-{right})'
    elif isinstance(left, tuple) and isinstance(right, tuple) and len(left) == len(right):
        yield from (f'({a}-{b})' for a, b in zip(left, right))
    else:
        raise UnsupportedOperation('vector equations require two vectors of the same length')


NESTED_SCALAR = frozenset({'D', 'Integrate', 'Sum', 'Product', 'Limit', 'Expand', 'Factor',
                           'Together', 'Cancel', 'Simplify', 'FullSimplify', 'Refine', 'Det', 'MatrixRank'})


def translate(expr):
    steps = []

    def compile_scalar(node):
        if node.kind == 'call' and node.name in NESTED_SCALAR:
            step = translate_call(node, compile_scalar)
            name = f'vcnested{len(steps)}'
            steps.append(dict(step, bind=name))
            return name
        return scalar(node, compile_scalar)

    request = translate_call(expr, compile_scalar)
    if steps:
        request['nested'] = steps
    return request


def translate_call(expr, scalar):
    head, args = expr.name, expr.args
    request = {'repeats': 1, 'warm_up': False}
    def simplification_input(node):
        if is_condition(node):
            request['condition_result'] = True
            return condition(node, scalar)
        return scalar(node)

    if head in {'Simplify', 'FullSimplify', 'Refine'} and len(args) == 1:
        request.update(operation=SCALAR[head], expressions=[simplification_input(args[0])])
    elif head in SCALAR and len(args) == 1:
        request.update(operation=SCALAR[head], expressions=[scalar(args[0])])
    elif head in {'Simplify', 'FullSimplify', 'Refine'} and len(args) == 2:
        premise = args[1]
        if premise.name in ('->', 'Rule') and len(premise.args) == 2 and premise.args[0].name == 'Assumptions':
            premise = premise.args[1]
        request.update(operation=SCALAR[head], expressions=[simplification_input(args[0])], assumption=condition(premise, scalar))
    elif head == 'Apart' and len(args) in (1, 2):
        if len(args) == 2:
            variable_name = symbol(args[1])
        else:
            pending = [args[0]]
            symbols = set()
            while pending:
                node = pending.pop()
                if node.kind == 'symbol' and node.name not in WOLFRAM_CONSTANTS:
                    symbols.add(node.name)
                pending.extend(node.args)
            if len(symbols) != 1:
                raise UnsupportedOperation('partial fractions require an unambiguous variable')
            variable_name = variable(symbols.pop())
        request.update(operation='apart', expressions=[scalar(args[0])], variables=[variable_name])
    elif head in MATRIX and len(args) == (2 if head in {'CharacteristicPolynomial', 'LinearSolve'} else 1):
        request.update(operation=MATRIX[head], matrix=matrix_rows(args[0], element=scalar))
        if head == 'LinearSolve':
            request['right_side'] = matrix_rows(args[1], allow_vector=True, element=scalar)
        elif head == 'CharacteristicPolynomial':
            request['variables'] = [symbol(args[1])]
        elif head == 'Eigenvalues':
            request['variables'] = ['vccorpuslambda']
        if head in {'Eigenvalues', 'NullSpace'}:
            request['list_result'] = True
    elif head in {'Integrate', 'Sum', 'Product'} and len(args) == 2:
        if head == 'Integrate' and args[1].kind == 'symbol':
            var = args[1]
        else:
            spec = list_args(args[1])
            if head in {'Sum', 'Product'} and len(spec) == 2 and spec[1].name != 'List':
                var, hi = spec
                request.update(lower='1', upper=scalar(hi))
            elif len(spec) == 3 or (head in {'Sum', 'Product'} and len(spec) == 4
                                    and spec[3].kind == 'integer' and int(spec[3].name) == 1):
                var, lo, hi = spec[:3]
                request.update(lower=scalar(lo), upper=scalar(hi))
            else:
                raise UnsupportedOperation('requires unit-step lower and upper bounds')
        request.update(operation=head.lower(), expressions=[scalar(args[0])], variables=[symbol(var)])
    elif head == 'D' and len(args) == 2:
        var, order = args[1], 1
        if var.kind != 'symbol':
            spec = list_args(var)
            if len(spec) != 2 or spec[1].kind != 'integer' or int(spec[1].name) > 1000:
                raise UnsupportedOperation('requires a fixed derivative order at most 1000')
            var, order = spec[0], int(spec[1].name)
        request.update(operation='derivative', expressions=[scalar(args[0])], variables=[symbol(var)],
                       derivative_order=order)
    elif head == 'Solve' and (len(args) == 2 or len(args) == 3 and args[2].kind == 'symbol' and args[2].name in {'Complexes', 'Reals', 'Integers'}):
        eqs, variables = args[:2]
        variables = list_args(variables) if variables.name == 'List' else (variables,)
        if not variables:
            raise UnsupportedOperation('requires explicit variables')
        differences = list(_equation_differences(eqs, scalar))
        request.update(operation='solve', expressions=differences, variables=list(map(symbol, variables)))
        if len(args) == 3 and args[2].name != 'Complexes':
            request['symbol_domains'] = dict.fromkeys(request['variables'], args[2].name)
    elif head == 'Series' and len(args) == 2:
        spec = list_args(args[1])
        if len(spec) != 3 or spec[2].kind != 'integer':
            raise UnsupportedOperation('requires an explicit nonnegative series order')
        request.update(operation='series', expressions=[scalar(args[0])], variables=[symbol(spec[0])],
                       at=scalar(spec[1]), up_to=scalar(spec[2]), list_result=True, series_cutoff=True)
    elif head == 'Limit' and len(args) in (2, 3):
        def rule(node):
            if len(node.args) == 2 and node.name in {'->', 'Rule'}:
                return node.args
            raise UnsupportedOperation('requires an explicit limit rule')
        var, target = rule(args[1])
        side = 'both' if target.name == 'Infinity' or (
            target.kind == 'prefix' and target.args[0].name == 'Infinity') else 'right'
        if len(args) == 3:
            option, value = rule(args[2])
            directions = {'1': 'left', '(-1)': 'right'}
            if option.name != 'Direction' or scalar(value) not in directions:
                raise UnsupportedOperation('unsupported limit direction')
            side = directions[scalar(value)]
        request.update(operation='limit', expressions=[scalar(args[0])], variables=[symbol(var)],
                       to=scalar(target), side=side)
    else:
        raise UnsupportedOperation('operation or argument form not supported')
    return request
