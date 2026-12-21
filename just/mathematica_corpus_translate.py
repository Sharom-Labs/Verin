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
SOLVE_RESTRICTIONS = (set(RELATION) | set(RELATION.values())) - {'Equal', '=='} | {'True', 'False'}
SOLVE_DOMAINS = {'Complexes', 'Reals', 'Integers'}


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


def _explicit_polynomial(node):
    """Plain integer-coefficient polynomial syntax for implicit zero equations."""
    if node.kind == 'integer':
        return True
    if node.kind == 'symbol':
        return node.name not in WOLFRAM_CONSTANTS
    if node.kind == 'prefix':
        return _explicit_polynomial(node.args[0])
    if node.name in {'+', '-', '*', 'Plus', 'Times'} and node.args:
        return all(map(_explicit_polynomial, node.args))
    if node.name in {'^', 'Power'} and len(node.args) == 2:
        base, exponent = node.args
        return exponent.kind == 'integer' and _explicit_polynomial(base)
    return False


def _solve_clauses(node, scalar, ordered, *, implicit_zero):
    """Yield (is_equation, residual or predicate) for the full conjunction."""
    if node.name in {'List', 'And', '&&'} and node.args:
        for child in node.args:
            yield from _solve_clauses(child, scalar, ordered, implicit_zero=implicit_zero)
        return
    if node.name not in {'==', 'Equal'}:
        if node.name in SOLVE_RESTRICTIONS:
            if RELATION.get(node.name, node.name) in {'<', '<=', '>', '>='}:
                # An ordered bare symbol must be real. A real expression such
                # as x^2, on the other hand, need not have real inputs.
                ordered.update(symbol(arg) for arg in node.args
                               if arg.kind == 'symbol' and arg.name not in WOLFRAM_CONSTANTS)
            yield False, condition(node, scalar)
            return
        if implicit_zero and _explicit_polynomial(node):
            yield True, scalar(node)
            return
        raise UnsupportedOperation('requires a conjunction of explicit equations or restrictions')
    if len(node.args) != 2:
        raise UnsupportedOperation('requires two sides to an equation')
    left, right = (_equation_side(arg, scalar) for arg in node.args)
    if isinstance(left, str) and isinstance(right, str):
        yield True, f'({left}-{right})'
    elif isinstance(left, tuple) and isinstance(right, tuple) and len(left) == len(right):
        yield from ((True, f'({a}-{b})') for a, b in zip(left, right))
    else:
        raise UnsupportedOperation('vector equations require two vectors of the same length')


def _elementary_variables(node):
    """Free symbols only in the grammar without nested operations or binders."""
    if node.kind == 'call' and node.name in OPERATIONS:
        raise UnsupportedOperation('cannot infer symbol scope through nested operations')
    if node.kind == 'symbol' and node.name not in WOLFRAM_CONSTANTS:
        yield symbol(node)
    for arg in node.args:
        yield from _elementary_variables(arg)


def _solve_request(head, args, scalar):
    """Lower the shared fragment of Solve and Reduce to the existing solver."""
    if not args:
        raise UnsupportedOperation('requires a formula')
    formula, *spec = args
    domain = None
    if spec and spec[-1].kind == 'symbol' and spec[-1].name in SOLVE_DOMAINS:
        domain = spec.pop().name
    eliminated = []
    if head in {'Solve', 'Reduce'} and len(spec) == 2 and spec[-1].name == 'List':
        eliminated = list(map(symbol, list_args(spec.pop())))
        if not eliminated:
            raise UnsupportedOperation('requires a nonempty elimination list')
    if len(spec) == 1:
        node = spec[0]
        variables = list_args(node) if node.name == 'List' else (node,)
        variables = list(map(symbol, variables))
    elif not spec:
        # With no variable list, solve for all free variables. Infer only in
        # the elementary grammar, where there are no binders to inspect.
        variables = list(dict.fromkeys(_elementary_variables(formula)))
    else:
        raise UnsupportedOperation('requires explicit variables and an optional supported domain')
    if not variables:
        raise UnsupportedOperation('requires nonempty variables')
    unknowns = variables + eliminated
    if eliminated and len(unknowns) != len(set(unknowns)):
        raise UnsupportedOperation('kept and eliminated variables must be distinct')
    comparison_symbols = None
    if head == 'Reduce':
        try:
            comparison_symbols = list(dict.fromkeys([*unknowns, *_elementary_variables(formula)]))
        except UnsupportedOperation:
            if eliminated or domain in {'Reals', 'Integers'}:
                raise
        if domain == 'Integers' and set(comparison_symbols) - set(unknowns):
            raise UnsupportedOperation('integer-domain Reduce with free parameters is not compared')

    equations, restrictions = [], []
    ordered = set()
    for equality, clause in _solve_clauses(formula, scalar, ordered, implicit_zero=head == 'NSolve'):
        (equations if equality else restrictions).append(clause)
    request = dict(operation='solve', expressions=equations, variables=unknowns)
    if eliminated:
        request['retained_variables'] = variables
    if head == 'NSolve':
        if not equations or set(_elementary_variables(formula)) - set(variables):
            raise UnsupportedOperation('numerical comparison requires explicit equations without free parameters')
        request['numeric_solution_points'] = True
    if restrictions:
        request['restrictions'] = restrictions
    # Reduce over Reals constrains both unknowns and free parameters.
    # Only the requested unknowns go to solve as elimination variables.
    domain_symbols = comparison_symbols if head == 'Reduce' and domain == 'Reals' else unknowns
    domains = (dict.fromkeys(domain_symbols, domain) if domain in {'Reals', 'Integers'}
               else {var: 'Reals' for var in unknowns if var in ordered})
    if domains:
        request['symbol_domains'] = domains
    if head == 'Solve' and not domains and not restrictions and not eliminated:
        try:
            parameters = sorted(set(_elementary_variables(formula)) - set(unknowns))
        except UnsupportedOperation:
            pass  # Generic comparison needs an enumerable parameter scope.
        else:
            if parameters:
                request['generic_solve_parameters'] = parameters
    if comparison_symbols is not None:
        request['comparison_symbols'] = [name for name in comparison_symbols if name not in eliminated]
        all_real = all(domains.get(name) == 'Reals' for name in request['comparison_symbols'])
        if not eliminated:
            request['reduce_case_predicate'] = True
        if all_real:
            request['comparison_over_reals'] = True
            if len(unknowns) == 1:
                request['real_solution_predicate'] = True
    return request


def _derivative_spec(node):
    if node.kind == 'symbol':
        return symbol(node), 1
    spec = list_args(node)
    if len(spec) != 2 or spec[1].kind != 'integer' or not 0 <= int(spec[1].name) <= 1000:
        raise UnsupportedOperation('requires a fixed derivative order from 0 to 1000')
    return symbol(spec[0]), int(spec[1].name)


def _derivative_request(args, scalar):
    value, *specs = args
    if (len(specs) == 1 and specs[0].name == 'List' and len(specs[0].args) == 1
            and specs[0].args[0].name == 'List'):
        variables = list_args(specs[0].args[0])
        if not variables:
            raise UnsupportedOperation('requires a nonempty list of differentiation variables')
        components = list_args(value)
        if not components or any(component.name == 'List' for component in components):
            raise UnsupportedOperation('requires a nonempty flat vector for a Jacobian')
        # Wolfram orders the Jacobian by component first, then variable,
        # matching the native API's rows and columns.
        return dict(operation='jacobian', matrix=matrix_rows(value, allow_vector=True, element=scalar),
                    variables=list(map(symbol, variables)))

    # D[D[f,x],y] applies the same ordered scalar derivatives as D[f,x,y].
    # In particular, a vector result need not pass through a scalar temporary.
    groups = [specs]
    while value.kind == 'call' and value.name == 'D' and len(value.args) >= 2:
        value, *inner = value.args
        groups.append(inner)
    variables, orders = zip(*(_derivative_spec(spec) for group in reversed(groups) for spec in group))
    if sum(orders) > 1000:
        raise UnsupportedOperation('requires a total derivative order at most 1000')
    vector = value.name == 'List'
    components = list_args(value) if vector else (value,)
    if not components or any(component.name == 'List' for component in components):
        raise UnsupportedOperation('requires a scalar or a nonempty flat vector')
    request = dict(operation='derivative', expressions=list(map(scalar, components)),
                   variables=list(variables))
    if len(orders) == 1:
        request['derivative_order'] = orders[0]
    else:
        request['derivative_orders'] = list(orders)
    if vector:
        request['list_result'] = True
    return request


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
    elif head == 'D' and len(args) >= 2:
        request.update(_derivative_request(args, scalar))
    elif head in {'Solve', 'Reduce', 'NSolve'}:
        request.update(_solve_request(head, args, scalar))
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
