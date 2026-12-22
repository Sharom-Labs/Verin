"""Compare finite numerical point sets with cached machine-number answers.

Use exact decimal coordinates and certified enclosures for the engine side.
The comparison is a tolerance check, not a proof of exact equality. Repeated
identical reference tuples count once: multiplicity is outside this contract.
"""

from fractions import Fraction
import json

from mathematica_corpus_answers import IncompleteAnswer
from mathematica_corpus_syntax import UnsupportedSyntax, parse, validate


TOLERANCE = Fraction(1, 10**12)


def _number(node):
    if node.kind in {'integer', 'decimal'}:
        mantissa, _, exponent = node.name.partition('*^')
        if len(mantissa) > 256 or len(exponent) > 5 or abs(int(exponent or '0')) > 1024:
            raise UnsupportedSyntax('numeric coordinate too large')
        return Fraction(mantissa + ('e' + exponent if exponent else '')), Fraction(0)
    if node.kind == 'symbol' and node.name == 'I':
        return Fraction(0), Fraction(1)
    if node.kind == 'prefix' and node.name == '-':
        x, y = _number(node.args[0])
        return -x, -y
    if node.kind == 'infix' and node.name in '+-*':
        (a, b), (x, y) = map(_number, node.args)
        if node.name == '*':
            return a*x - b*y, a*y + b*x
        if node.name == '+':
            return a+x, b+y
        return a-x, b-y
    raise UnsupportedSyntax('expected a finite decimal or complex numeric coordinate')


def reference_points(text, variables):
    result = validate(parse(text, answer=True, decimal_answer=True), answer=True)
    if result.kind != 'call' or result.name != 'List':
        raise UnsupportedSyntax('expected a list of numerical solution rules')
    points = {}
    for item in result.args:
        if item.kind != 'call' or item.name != 'List':
            raise UnsupportedSyntax('expected rules for each numerical solution')
        assignments = {}
        for rule in item.args:
            if (rule.kind, rule.name) not in {('infix', '->'), ('call', 'Rule')} or len(rule.args) != 2:
                raise UnsupportedSyntax('expected one variable assignment')
            target, value = rule.args
            if target.kind != 'symbol' or target.name in assignments:
                raise UnsupportedSyntax('expected distinct solution variables')
            assignments[target.name] = _number(value)
        if assignments.keys() != set(variables):
            raise UnsupportedSyntax('solution must assign each requested variable')
        points[tuple(assignments[var] for var in variables)] = None
    return tuple(points)


def _boxes(text, arity):
    if not text.startswith('{'):
        raise IncompleteAnswer('not an unguarded complete numerical solution set')
    try:
        points = json.loads(text)['numeric_solution']
        if not isinstance(points, list):
            raise TypeError
        result = []
        for point in points:
            if not isinstance(point, list) or len(point) != arity:
                raise TypeError
            coordinates = []
            for coordinate in point:
                if not isinstance(coordinate, list) or len(coordinate) not in (1, 2):
                    raise TypeError
                sides = []
                for bounds in coordinate:
                    if not isinstance(bounds, list) or len(bounds) != 2 or not all(isinstance(x, str) for x in bounds):
                        raise TypeError
                    lo, hi = map(Fraction, bounds)
                    if lo > hi:
                        raise ValueError
                    sides.append((lo, hi))
                coordinates.append(sides if len(sides) == 2 else [sides[0], (Fraction(0), Fraction(0))])
            result.append(coordinates)
        return result
    except (KeyError, ValueError, TypeError, ZeroDivisionError, RecursionError) as e:
        raise UnsupportedSyntax('invalid numerical solution enclosure') from e


def _match(point, box):
    overlaps, contains = True, True
    for (real, imag), (real_bounds, imaginary_bounds) in zip(point, box, strict=True):
        tolerance = TOLERANCE * max(1, abs(real), abs(imag))
        for center, (lower, upper) in zip((real, imag), (real_bounds, imaginary_bounds), strict=True):
            lo, hi = center - tolerance, center + tolerance
            overlaps &= lower <= hi and lo <= upper
            contains &= lo <= lower and upper <= hi
    return overlaps, contains


def verdict(reference_text, engine_text, variables):
    """Match complete point sets in both directions, with no ambiguous pairing."""
    boxes = _boxes(engine_text, len(variables))
    points = reference_points(reference_text, variables)
    row_counts = [0] * len(points)
    col_counts = [0] * len(boxes)
    certain = True
    for i, point in enumerate(points):
        for j, box in enumerate(boxes):
            possible, inside = _match(point, box)
            if possible:
                row_counts[i] += 1
                col_counts[j] += 1
                certain &= inside
    if 0 in row_counts or 0 in col_counts:
        return 'disagrees'
    if certain and all(n == 1 for n in row_counts + col_counts):
        return 'agrees'
    return 'inconclusive'
