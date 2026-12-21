"""Translate an explicit subset of Wolfram expressions to sweep requests."""

from mathematica_corpus_syntax import CONSTANTS as WOLFRAM_CONSTANTS, UnsupportedSyntax, variable

SCALAR = {
    'Expand': 'expand', 'Factor': 'factor', 'Simplify': 'simplify',
    'FullSimplify': 'simplify',
}
MATRIX = {'Det': 'determinant', 'Inverse': 'inverse', 'MatrixRank': 'matrix_rank',
          'Eigenvalues': 'matrix_spectrum', 'CharacteristicPolynomial': 'characteristic_polynomial'}
FUNCTIONS = {name: name.lower() for name in 'Sin Cos Tan Sinh Cosh Tanh Exp Log Sqrt Abs'.split()}
FUNCTIONS.update({'ArcSin': 'arcsin', 'ArcCos': 'arccos', 'ArcTan': 'arctan'})
CONSTANTS = {'Pi': 'pi', 'I': 'I', 'E': 'E', 'Infinity': 'infinity'}


class UnsupportedOperation(ValueError):
    pass


def scalar(node):
    if node.kind == 'integer':
        return node.name
    if node.kind == 'symbol':
        if node.name in WOLFRAM_CONSTANTS and node.name not in CONSTANTS:
            raise UnsupportedSyntax('unsupported scalar constant')
        return CONSTANTS.get(node.name, variable(node.name))
    if node.kind == 'prefix':
        return f'(-{scalar(node.args[0])})'
    if node.kind == 'infix' and node.name in '+-*/^':
        left, right = map(scalar, node.args)
        return f'({left}{node.name}{right})'
    if node.kind == 'call' and node.name in FUNCTIONS and len(node.args) == 1:
        return f'{FUNCTIONS[node.name]}({scalar(node.args[0])})'
    if node.kind == 'call' and node.name in {'Power', 'Rational'} and len(node.args) == 2:
        left, right = map(scalar, node.args)
        return f'({left}{"^" if node.name == "Power" else "/"}{right})'
    if node.kind == 'call' and node.name in {'Plus', 'Times'} and node.args:
        return '(' + ('+' if node.name == 'Plus' else '*').join(map(scalar, node.args)) + ')'
    raise UnsupportedSyntax('expression syntax not translated')


def list_args(node):
    if node.kind != 'call' or node.name != 'List':
        raise UnsupportedOperation('requires an explicit list')
    return node.args


def symbol(node):
    if node.kind != 'symbol' or node.name in WOLFRAM_CONSTANTS:
        raise UnsupportedOperation('requires a symbolic variable')
    return variable(node.name)


def translate(expr):
    head, args = expr.name, expr.args
    request = {'repeats': 1, 'warm_up': False}
    if head in SCALAR and len(args) == 1:
        request.update(operation=SCALAR[head], expressions=[scalar(args[0])])
    elif head in MATRIX and len(args) == (2 if head == 'CharacteristicPolynomial' else 1):
        rows = [list_args(row) for row in list_args(args[0])]
        if not rows or not rows[0] or any(len(row) != len(rows[0]) for row in rows):
            raise UnsupportedOperation('requires a nonempty rectangular matrix')
        request.update(operation=MATRIX[head], matrix=[list(map(scalar, row)) for row in rows])
        if head == 'CharacteristicPolynomial':
            request['variables'] = [symbol(args[1])]
        elif head == 'Eigenvalues':
            request['variables'] = ['vccorpuslambda']
    elif head in {'Integrate', 'Sum'} and len(args) == 2:
        if head == 'Integrate' and args[1].kind == 'symbol':
            var = args[1]
        else:
            spec = list_args(args[1])
            if len(spec) != 3:
                raise UnsupportedOperation('requires explicit lower and upper bounds')
            var, lo, hi = spec
            request.update(lower=scalar(lo), upper=scalar(hi))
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
    elif head == 'Solve' and (len(args) == 2 or len(args) == 3 and args[2].name == 'Complexes'):
        eqs, variables = args[:2]
        eqs = list_args(eqs) if eqs.name == 'List' else (eqs,)
        variables = list_args(variables) if variables.name == 'List' else (variables,)
        if not eqs or not variables or any(eq.name not in {'==', 'Equal'} or len(eq.args) != 2 for eq in eqs):
            raise UnsupportedOperation('requires explicit equations and variables')
        differences = [f'({scalar(eq.args[0])}-{scalar(eq.args[1])})' for eq in eqs]
        request.update(operation='solve', expressions=differences, variables=list(map(symbol, variables)))
    elif head == 'Series' and len(args) == 2:
        spec = list_args(args[1])
        if len(spec) != 3 or spec[2].kind != 'integer':
            raise UnsupportedOperation('requires an explicit nonnegative series order')
        request.update(operation='series', expressions=[scalar(args[0])], variables=[symbol(spec[0])],
                       at=scalar(spec[1]), up_to=scalar(spec[2]))
    elif head == 'Limit' and len(args) in (2, 3):
        def rule(node):
            if len(node.args) == 2 and node.name in {'->', 'Rule'}:
                return node.args
            raise UnsupportedOperation('requires an explicit limit rule')
        var, target = rule(args[1])
        side = 'both' if target.name == 'Infinity' or (
            target.kind == 'prefix' and target.args[0].name == 'Infinity') else None
        if len(args) == 3:
            option, value = rule(args[2])
            directions = {'1': 'left', '(-1)': 'right'}
            if option.name != 'Direction' or scalar(value) not in directions:
                raise UnsupportedOperation('unsupported limit direction')
            side = directions[scalar(value)]
        if side is None:
            raise UnsupportedOperation('requires an explicit finite limit direction')
        request.update(operation='limit', expressions=[scalar(args[0])], variables=[symbol(var)],
                       to=scalar(target), side=side)
    else:
        raise UnsupportedOperation('operation or argument form not supported')
    return request
