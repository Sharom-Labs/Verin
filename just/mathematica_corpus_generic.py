"""Select a finite Solve branch on a dense complex polynomial domain.

This prepares a comparison, not a proof. The external checker must prove
that the excluded polynomials are nonzero and compare the symbolic points
on the resulting domain. It does not compare exceptional parameters.
"""

import ast

from mathematica_corpus_answers import IncompleteAnswer, engine_answer


def _call(node, name, arity=None):
    return (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
            and node.func.id == name and not node.keywords
            and (arity is None or len(node.args) == arity))


def _integer(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        inner = _integer(node.operand)
        if inner is not None:
            return -inner if isinstance(node.op, ast.USub) else inner
    if _call(node, 'Integer', 1):
        return _integer(node.args[0])
    return None


def _polynomial(node, parameters):
    if _integer(node) is not None:
        return True
    if isinstance(node, ast.Name):
        return node.id in parameters
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        return _polynomial(node.operand, parameters)
    if _call(node, 'Rational', 2):
        return _integer(node.args[0]) is not None and _integer(node.args[1]) not in (None, 0)
    if isinstance(node, ast.BinOp):
        if not _polynomial(node.left, parameters):
            return False
        if isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)):
            return _polynomial(node.right, parameters)
        if isinstance(node.op, ast.Div):
            return _integer(node.right) not in (None, 0)
        if isinstance(node.op, ast.Pow):
            exponent = _integer(node.right)
            return exponent is not None and exponent > 0
    return False


def _generic_truth(node, parameters, excluded):
    if isinstance(node, ast.Constant) and type(node.value) is bool:
        return node.value
    if (isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name)
            and node.value.id == 'Condition' and node.attr in {'true', 'false'}):
        return node.attr == 'true'
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Invert):
        return not _generic_truth(node.operand, parameters, excluded)
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.BitAnd, ast.BitOr)):
        left = _generic_truth(node.left, parameters, excluded)
        right = _generic_truth(node.right, parameters, excluded)
        return (left and right) if isinstance(node.op, ast.BitAnd) else (left or right)
    if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
            and node.func.attr in {'equal_to', 'not_equal_to'} and not node.keywords
            and len(node.args) == 1):
        left, right = node.func.value, node.args[0]
        if _polynomial(left, parameters) and _polynomial(right, parameters):
            a, b = _integer(left), _integer(right)
            if a is not None and b is not None:
                equal = a == b
            elif ast.dump(left) == ast.dump(right):
                equal = True
            else:
                # The proof must check that this difference is not identically
                # zero before relying on the choice of branch made here.
                excluded.add(ast.unparse(ast.BinOp(left=left, op=ast.Sub(), right=right)))
                equal = False
            return equal == (node.func.attr == 'equal_to')
    raise IncompleteAnswer('generic Solve needs polynomial case conditions in the free parameters')


def finite_generic_branch(text, parameters):
    """Return a rendered point set and the polynomials assumed nonzero."""
    try:
        node = ast.parse(text, mode='eval').body
    except SyntaxError as e:
        raise IncompleteAnswer('invalid generic solution code') from e
    if _call(node, 'solution', 3):
        node = node.args[2]
    excluded = set()
    if _call(node, 'Piecewise'):
        for case in node.args:
            if not isinstance(case, ast.Tuple) or len(case.elts) != 2:
                raise IncompleteAnswer('unrecognised conditional solution')
            points, condition = case.elts
            if _generic_truth(condition, parameters, excluded):
                node = points
                break
        else:
            raise IncompleteAnswer('no Solve case covers the generic parameter domain')
    points, guards = engine_answer(ast.unparse(node), solve=True)
    if guards:
        raise IncompleteAnswer('guarded generic solution')
    polynomials = [engine_answer(term)[0] for term in sorted(excluded)]
    return points, polynomials


def generic_proof(variables, parameters, polynomials):
    """Verify the dense domain and compare both complete point predicates."""
    unknowns = '{' + ','.join('Global`' + name for name in variables) + '}'
    free = '{' + ','.join('Global`' + name for name in parameters) + '}'
    scope = '{' + ','.join('Global`' + name for name in [*variables, *parameters]) + '}'
    excluded = '{' + ','.join(polynomials) + '}'
    point_predicate = f'Or @@ ((And @@ MapThread[Equal, {{{unknowns}, #}}]) & /@ '
    return (
        f'With[{{ps = {excluded}, n = Length[{unknowns}]}}, '
        'If[ListQ[r] && ListQ[c] && AllTrue[r, ListQ[#] && AllTrue[#, MatchQ[#, _Rule] &] &] && '
        f'AllTrue[r, Sort[First /@ #] === Sort[{unknowns}] &] && '
        f'AllTrue[ps, PolynomialQ[#, {free}] && Expand[#] =!= 0 &], '
        f'With[{{ms = ({unknowns} /. # &) /@ r, cs = If[n === 1, List /@ c, c]}}, '
        'If[AllTrue[Join[ms,cs], ListQ[#] && Length[#] === n && NoneTrue[#, ListQ] &] && '
        f'FreeQ[{{ms,cs}}, Alternatives @@ {unknowns}], '
        f'With[{{refPoints = {point_predicate}ms), gotPoints = {point_predicate}cs)}}, '
        f'Resolve[Apply[ForAll, {{{scope}, Implies[And @@ ((# != 0 &) /@ ps), '
        'Equivalent[refPoints, gotPoints]]}], Complexes]], Indeterminate]], Indeterminate]]'
    )
