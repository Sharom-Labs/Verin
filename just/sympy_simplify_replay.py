"""Rank a stored SymPy call corpus, with no SymPy import during replay.

Each scalar call is an input challenge for the general simplifier, not a
claim to implement the SymPy operation's exact API or output form. Keep
untranslated, unverified, and non-scalar calls in the coverage denominator.
"""

import argparse
import ast
import copy
import gzip
import hashlib
import json
import re
import statistics
import subprocess
from pathlib import Path
from fractions import Fraction
from collections import Counter

import mathematica_kernel as kernel
import mathematica_verin as verin
from mathematica_simplify import CHECK, condition, held_conditions, wolfram_expression

LIMIT = 10
MODES = {'passes': 'Simplify', 'search': 'FullSimplify'}
ROOT = Path(__file__).resolve().parent.parent

# Explicit meanings only. Guessing unfamiliar printed names can turn a
# translation failure into an apparently correct (or incorrect) answer.
HEADS = {
    'sin': ('sin', 'Sin'), 'cos': ('cos', 'Cos'), 'tan': ('tan', 'Tan'),
    'cot': ('cot', 'Cot'), 'sec': ('sec', 'Sec'), 'csc': ('csc', 'Csc'),
    'asin': ('arcsin', 'ArcSin'), 'acos': ('arccos', 'ArcCos'), 'atan': ('arctan', 'ArcTan'),
    'sinh': ('sinh', 'Sinh'), 'cosh': ('cosh', 'Cosh'), 'tanh': ('tanh', 'Tanh'),
    'asinh': ('arsinh', 'ArcSinh'), 'acosh': ('arcosh', 'ArcCosh'), 'atanh': ('artanh', 'ArcTanh'),
    'exp': ('exp', 'Exp'), 'log': ('log', 'Log'), 'Abs': ('abs', 'Abs'),
    'sign': ('sign', 'Sign'), 'gamma': ('gamma', 'Gamma'), 'factorial': ('factorial', 'Factorial'),
    'erf': ('error_function', 'Erf'), 'besselj': ('bessel_j', 'BesselJ'),
    'coth': ('coth', 'Coth'), 'csch': ('csch', 'Csch'), 'sech': ('sech', 'Sech'),
    'KroneckerDelta': ('kronecker_delta', 'KroneckerDelta'),
}
RELATIONS = {
    'Equality': ('=', 'Equal'), 'Unequality': ('≠', 'Unequal'),
    'StrictLessThan': ('<', 'Less'), 'LessThan': ('≤', 'LessEqual'),
    'StrictGreaterThan': ('>', 'Greater'), 'GreaterThan': ('≥', 'GreaterEqual'),
}
LOGIC = {'And': ('and', 'And'), 'Or': ('or', 'Or'), 'Not': ('not', 'Not')}
CONSTANTS = {
    'BooleanTrue': ('true', 'True'), 'BooleanFalse': ('false', 'False'),
    'Pi': ('pi', 'Pi'), 'Exp1': ('E', 'E'), 'ImaginaryUnit': ('I', 'I'),
    'Infinity': ('oo', 'Infinity'), 'NegativeInfinity': ('-oo', '-Infinity'),
    'NaN': ('nan', 'Indeterminate'),
}
# If a property is false because a broader property is asserted (for example
# nonreal follows from imaginary), the false entry still carries information.
PROPERTIES = {
    'integer': 'Element[{x}, Integers]', 'rational': 'Element[{x}, Rationals]',
    'real': 'Element[{x}, Reals]', 'complex': 'Element[{x}, Complexes]',
    'algebraic': 'Element[{x}, Algebraics]', 'transcendental': 'Not[Element[{x}, Algebraics]]',
    'imaginary': '(Re[{x}] == 0 && {x} != 0)',
    'positive': '{x} > 0', 'negative': '{x} < 0', 'zero': '{x} == 0',
    'nonnegative': '{x} >= 0', 'nonpositive': '{x} <= 0', 'nonzero': '(Element[{x}, Reals] && {x} != 0)',
    'even': '(Element[{x}, Integers] && Mod[{x}, 2] == 0)',
    'odd': '(Element[{x}, Integers] && Mod[{x}, 2] == 1)',
    'prime': 'PrimeQ[{x}]', 'composite': '({x} > 1 && Element[{x}, Integers] && !PrimeQ[{x}])',
    'irrational': '(Element[{x}, Reals] && !Element[{x}, Rationals])',
    'finite': 'Element[{x}, Complexes]', 'infinite': 'Not[Element[{x}, Complexes]]',
    'extended_real': '(Element[{x}, Reals] || {x} == Infinity || {x} == -Infinity)',
}


class Untranslated(ValueError):
    pass


def domain(a):
    """Only declare facts implied by the reference; a weaker domain is safe."""
    if a.get('integer'):
        return 'Naturals' if a.get('nonnegative') else 'Integers'
    signs = ('positive', 'negative', 'nonnegative', 'nonpositive')
    for sign in signs:
        if a.get(sign):
            return {'positive': 'PositiveReals', 'negative': 'NegativeReals',
                    'nonnegative': 'NonnegativeReals', 'nonpositive': 'NonpositiveReals'}[sign]
    for prop, name in [('rational', 'Rationals'), ('real', 'Reals'), ('extended_real', 'ExtendedReals')]:
        if a.get(prop):
            return name
    return 'Complexes'


class Scalar:
    def __init__(self):
        self.symbols = {}
        self.functions = {}

    def forms(self, node):
        """Translate the inert tree into both parsers, with fresh symbol names."""
        t = node['type']
        if t in ('Integer', 'int'):
            value = str(int(node['value']))
            return value, value
        if t == 'Rational':
            p, q = int(node['numerator']), int(node['denominator'])
            return f'({p}/{q})', f'Rational[{p},{q}]'
        if t in ('Symbol', 'Dummy'):
            a = node['assumptions']
            if a.get('commutative') is False or a.get('complex') is False or a.get('infinite'):
                raise Untranslated('noncommutative or non-finite symbol')
            key = json.dumps(node, sort_keys=True)
            if key not in self.symbols:
                self.symbols[key] = (f'caseVar{len(self.symbols)}', a)
            name, _ = self.symbols[key]
            return name, name
        if t in CONSTANTS:
            return CONSTANTS[t]
        if t == 'bool':
            return CONSTANTS['BooleanTrue' if node['value'] else 'BooleanFalse']
        if t == 'Matrix':
            height, width = node['shape']
            if not height or not width:
                raise Untranslated('empty matrix')
            entries = [self.forms(child) for child in node['args']]
            if len(entries) != width * height:
                raise Untranslated('bad matrix shape')
            rows = [entries[i:i + width] for i in range(0, len(entries), width)]
            native = ['(' + ','.join(v for v, _ in r) + (',' if width == 1 else '') + ')' for r in rows]
            wolfram = ['{' + ','.join(w for _, w in r) + '}' for r in rows]
            return f'matrix({",".join(native)})', '{' + ','.join(wolfram) + '}'
        if t in RELATIONS:
            op, head = RELATIONS[t]
            (a, b), (c, d) = [self.forms(child) for child in node['args']]
            return f'(({a}) {op} ({c}))', f'{head}[{b},{d}]'
        if t == 'Piecewise':
            native, branches = [], []
            fallback = 'Undefined'
            for branch in node['args']:
                (v, w), (test, cond) = [self.forms(child) for child in branch['args']]
                native.extend([v, test])
                if cond == 'True':
                    fallback = w
                else:
                    branches.append('{' + w + ',' + cond + '}')
            return f'piecewise({",".join(native)})', 'Piecewise[{' + ','.join(branches) + '},' + fallback + ']'
        if t in ('Float', 'float', 'complex'):
            raise Untranslated('inexact reference')
        if t not in {'Add', 'Mul', 'Pow', 'UndefinedFunction', *HEADS, *LOGIC}:
            raise Untranslated(f'unsupported expression head {t}')
        args = [self.forms(child) for child in node.get('args', ())]
        native, wolfram = zip(*args) if args else ((), ())
        if t in ('Add', 'Mul'):
            glue = '+' if t == 'Add' else '*'
            return '(' + glue.join(native) + ')', f'{"Plus" if t == "Add" else "Times"}[{",".join(wolfram)}]'
        if t == 'Pow':
            base, exponent = native
            return f'(({base})**({exponent}))', f'Power[{",".join(wolfram)}]'
        if t == 'UndefinedFunction':
            name = node['name']
            n = w = self.functions.setdefault(name, f'caseFun{len(self.functions)}')
        else:
            n, w = (HEADS | LOGIC)[t]
        if t == 'log' and len(args) == 2:
            wolfram = wolfram[::-1]
        return f'{n}({",".join(native)})', f'{w}[{",".join(wolfram)}]'

    def assumptions(self):
        items = []
        for x, a in self.symbols.values():
            for prop, pattern in PROPERTIES.items():
                if prop not in a:
                    continue
                # PrimeQ only handles concrete numbers, never supply it as a
                # symbolic assumption (it would evaluate to False).
                if prop in ('prime', 'composite'):
                    continue
                test = pattern.format(x=x)
                items.append(f'({test})' if a[prop] else f'Not[{test}]')
        return 'And[' + ','.join(items) + ']'

    def probe_rules(self):
        points = []
        for k in range(8):
            substitutions = []
            for i, (x, a) in enumerate(self.symbols.values()):
                j = k + i
                if a.get('zero'):
                    value = '0'
                elif a.get('integer'):
                    value = str((2, 3, 5, 7)[j % 4] if a.get('prime') else
                                (4, 6, 8, 9)[j % 4] if a.get('composite') else
                                2 * (j % 4) + int(bool(a.get('odd'))) if a.get('even') or a.get('odd') else
                                j % 5)
                elif a.get('imaginary'):
                    value = f'{j + 1} I/7'
                elif a.get('transcendental'):
                    value = f'{j + 1} Pi/7'
                elif a.get('irrational') or a.get('rational') is False:
                    value = f'{j + 1} Sqrt[2]/7'
                elif a.get('real') is False or (not a.get('real') and k in (1, 4)):
                    value = f'({j + 1})/7+I/11'
                elif k in (0, 2, 3) and not a.get('nonzero'):
                    value = ('0', '1', '-1')[(k + i) % 3]
                elif k == 5 and not a.get('rational'):
                    value = 'Pi/2'
                else:
                    value = f'{j + 1}/7'
                if a.get('negative') or a.get('nonpositive'):
                    value = f'-Abs[{value}]' if value != '0' or a.get('negative') is not True else '-1'
                elif a.get('positive') or a.get('nonnegative'):
                    value = f'Abs[{value}]' if value != '0' or a.get('positive') is not True else '1'
                if value == '0' and a.get('nonzero'):
                    value = '2' if a.get('even') else '1'
                substitutions.append(f'{x} -> ({value})')
            for i, name in enumerate(self.functions.values()):
                body = ('0', 'Pi/2', 'Pi')[k] if k < 3 else f'{i + 1} + Total[{{##}}]'
                substitutions.append(f'{name} -> Function[{body}]')
            points.append('{' + ','.join(substitutions) + '}')
        return '{' + ','.join(dict.fromkeys(points)) + '}'


# Expression data is inert. Accept the exact numeric strings exercised by
# nsimplify, not arbitrary code or an approximation of a decimal string.
EXACT_STRING = re.compile(r'([+-]?[0-9]{1,4096})(?:/([+-]?[0-9]{1,4096}))?')


def exact_string(node):
    match = EXACT_STRING.fullmatch(node['value'].strip())
    if not match:
        raise Untranslated('not an exact integer or rational input string')
    p, q = int(match[1]), int(match[2]) if match[2] is not None else 1
    if not q:
        raise Untranslated('zero denominator in exact input string')
    value = Fraction(p, q)
    if value.denominator == 1:
        return dict(type='Integer', value=str(value.numerator))
    return dict(type='Rational', numerator=str(value.numerator), denominator=str(value.denominator))


def challenge(row):
    if row['status'] != 'ok':
        raise Untranslated('reference ' + row['status'])
    if not row.get('args') or 'answer' not in row:
        raise Untranslated('missing input or reference')
    # Arguments such as (numerator, denominator), a list of polynomials or
    # a generator are not automatically interchangeable with one expression.
    form = Scalar()
    first = row['args'][0]
    if first['type'] == 'str' and row.get('operation') == 'nsimplify':
        first = exact_string(first)
    expression, source = form.forms(first)
    # An unsupported reference should not prevent comparison on a supported
    # input. Translate a fresh copy first to avoid leaving partial bindings.
    reference_form = copy.deepcopy(form)
    try:
        _, expected = reference_form.forms(row['answer'])
    except Untranslated:
        expected = None
    else:
        form = reference_form
    return form, expression, source, expected


AUDIT = r'''
Clear[suiteEqual, suiteProbe, suiteAudit, suiteSize, suiteDefined, suiteFinite, suiteAlgebraicEqual, suiteWavePole];
(* Count the held result. Releasing it before measuring would credit the
   candidate with any transformations the Wolfram evaluator does for free. *)
suiteSize[HoldComplete[Rational[_Integer, _Integer] | Times[_Integer, Power[_Integer, -1]]]] := 1;
suiteSize[HoldComplete[Power[E, x_]]] := 1 + suiteSize[HoldComplete[x]];
suiteSize[HoldComplete[Sqrt[x_]]] := 2 + suiteSize[HoldComplete[x]];
suiteSize[HoldComplete[Identity[x_]]] := suiteSize[HoldComplete[x]];
suiteSize[h : HoldComplete[f_[args___]]] := 1 +
    Total[Table[suiteSize[Extract[h, {1, i}, HoldComplete]], {i, Length[HoldComplete[args]]}]];
suiteSize[HoldComplete[_]] := 1;
(* Inspect partial subexpressions before releasing the whole held term.
   A pole can otherwise turn into a finite value, e.g. 1/Cot[0] -> 0.
   Do not inspect inactive piecewise branches as if they were evaluated. *)
suiteWavePole[HoldComplete[(Tan | Sec)[t_]]] := TrueQ[Quiet[Cos[t] == 0]];
suiteWavePole[HoldComplete[(Cot | Csc)[t_]]] := TrueQ[Quiet[Sin[t] == 0]];
suiteWavePole[HoldComplete[(Tanh | Sech)[t_]]] := TrueQ[Quiet[Cosh[t] == 0]];
suiteWavePole[HoldComplete[(Coth | Csch)[t_]]] := TrueQ[Quiet[Sinh[t] == 0]];
suiteDefined[h_] := !FreeQ[h, _Piecewise] || (
    FreeQ[Cases[h, Power[b_, e_] :> If[comparisonUndefined[Quiet[b]] ||
        (TrueQ[Quiet[b == 0]] && TrueQ[Quiet[Re[e] <= 0]]),
        Undefined, True], {0, Infinity}], Undefined] &&
    FreeQ[Cases[h, t : ((Tan | Cot | Sec | Csc | Tanh | Coth | Sech | Csch)[_]) :>
        If[suiteWavePole[HoldComplete[t]] || comparisonUndefined[Quiet[t]], Undefined, True],
        {0, Infinity}], Undefined] &&
    FreeQ[Cases[h, t : ((Gamma | Factorial | Log)[___]) :>
        If[comparisonUndefined[Quiet[t]], Undefined, True], {0, Infinity}], Undefined]);
suiteAlgebraicEqual[a_, b_] := NumericQ[a] && NumericQ[b] && FreeQ[{a, b}, _Real] &&
    TrueQ[Quiet[RootReduce[a - b] === 0]];
suiteEqual[a_, b_, assumptions_] := TrueQ[a === b] ||
    TrueQ[TimeConstrained[Quiet[FullSimplify[a == b, Assumptions -> assumptions,
        TimeConstraint -> 0.2]], 0.5, False]] ||
    TrueQ[TimeConstrained[
        If[MatrixQ[a, NumericQ] && MatrixQ[b, NumericQ] && Dimensions[a] === Dimensions[b],
            And @@ MapThread[suiteAlgebraicEqual, {Flatten[a], Flatten[b]}], suiteAlgebraicEqual[a, b]],
        1, False]];
suiteFinite[v_] := comparisonFinite[v] || BooleanQ[v] || MatrixQ[v, comparisonFinite];
suiteProbe[source_, candidate_, guards_, point_] := Module[{a, b, g},
    a = If[suiteDefined[source /. point], Quiet[ReleaseHold[source /. point]], Undefined];
    b = If[suiteDefined[candidate /. point], Quiet[ReleaseHold[candidate /. point]], Undefined];
    g = Quiet[ReleaseHold[guards /. point]];
    Which[
        (comparisonWitness[a, b] || (BooleanQ[a] && BooleanQ[b] && a =!= b) ||
          (MatrixQ[a, NumericQ] && MatrixQ[b, NumericQ] &&
             (Dimensions[a] =!= Dimensions[b] || AnyTrue[Transpose[{Flatten[a], Flatten[b]}],
                comparisonWitness[#[[1]], #[[2]]] &]))) && AllTrue[g, TrueQ], "wrong-value",
        suiteFinite[a] && (comparisonUndefined[b] || MemberQ[g, False]), "lost-domain",
        comparisonUndefined[a] && suiteFinite[b] && AllTrue[g, TrueQ], "extended-domain",
        (suiteFinite[a] || suiteFinite[b]) && !AllTrue[g, MatchQ[#, True | False] &], "unverified-guard",
        suiteFinite[a] && suiteFinite[b] && AllTrue[g, TrueQ], "defined-pair",
        True, "no-witness"]];
suiteAudit[source_, candidate_, guards_, assumptions_, points_] := Module[
    {bindings, evidence, a, b, status, position, summary},
    If[points === {}, Return[<|"status" -> "unverified", "probes" -> 0|>]];
    bindings = comparisonUnbound[{source, candidate, guards} /. #] & /@ points;
    If[AnyTrue[bindings, # =!= {} &], Return[<|"status" -> "unbound", "missing" -> bindings|>]];
    evidence = (suiteProbe[source, candidate, guards, #] &) /@ points;
    {a, b} = ReleaseHold /@ {source, candidate};
    status = Which[
        MemberQ[evidence, "wrong-value"], "wrong-value",
        MemberQ[evidence, "lost-domain"], "lost-domain",
        MemberQ[evidence, "extended-domain"], "extended-domain",
        MemberQ[evidence, "unverified-guard"], "unverified-guard",
        MemberQ[evidence, "defined-pair"] && suiteEqual[a, b, assumptions], "value-equal",
        True, "unverified"];
    summary = <|"status" -> status, "probes" -> Length[points], "size" -> suiteSize[candidate]|>;
    position = FirstPosition[evidence, status, Missing[]];
    If[MissingQ[position], summary, Append[summary,
        "witness" -> ToString[Extract[points, position], InputForm]]]];
'''


def exchange(session, code, timeout):
    rows = session.run(code, timeout)
    return rows[0] if rows and isinstance(rows[0], dict) else {'error': 'no Wolfram reply'}


def measure_wolfram(session, source, form, strategy):
    assumptions = form.assumptions()
    extra = ', TimeConstraint -> 9.8' if strategy == 'search' else ''
    body = f'{MODES[strategy]}[suiteInput, Assumptions -> suiteAssumptions{extra}]'
    return exchange(session, f'''
        suiteInput = {wolfram_expression(source)};
        suiteAssumptions = {assumptions};
        {{suiteSamples, suiteResult}} = verinMeasure[{body}, 1, 0, {LIMIT}, {LIMIT}];
        verinEmit[<|"samples" -> suiteSamples, "result" -> ToString[suiteResult, InputForm]|>];
    ''', LIMIT + 3)


def measure_literal_batch(session, problems):
    # Only exact, closed input forms constructed by this module reach this
    # path. Every engine call has its own timing; the kernel and process also
    # have a strict whole-batch watchdog. A failed batch is retried singly.
    inputs = ','.join('{' + source + ',' + str(int(strategy == 'search')) + '}'
                      for source, strategy in problems)
    reply = exchange(session, f'''
        suiteLiteralResult[{{input_, mode_}}] := Module[{{samples, result}},
            {{samples, result}} = If[mode == 0,
                verinMeasure[Simplify[input], 1, 0, {LIMIT}, {LIMIT}],
                verinMeasure[FullSimplify[input, TimeConstraint -> 9.8], 1, 0, {LIMIT}, {LIMIT}]];
            <|"samples" -> samples, "result" -> ToString[result, InputForm]|>];
        verinEmit[<|"rows" -> (suiteLiteralResult /@ {{{inputs}}})|>];
    ''', LIMIT).get('rows')
    if isinstance(reply, list) and len(reply) == len(problems) and all(isinstance(row, dict) for row in reply):
        return reply
    return None


def native_result(text, *, local_guards=False):
    """Read code form without executing it. The caller must audit local guards."""
    node = ast.parse(text, mode='eval').body

    def held_call(n):
        return isinstance(n, ast.Call) and (
            isinstance(n.func, ast.Name) and n.func.id == 'Piecewise'
            or local_guards and isinstance(n.func, ast.Attribute) and n.func.attr == 'assume'
        )

    def convert(n):
        if (local_guards and isinstance(n, ast.Call)
                and isinstance(n.func, ast.Attribute) and n.func.attr == 'assume'):
            if len(n.args) != 1 or n.keywords:
                raise Untranslated('unrecognized local guard')
            return f'ConditionalExpression[{convert(n.func.value)},{convert(n.args[0])}]'
        if isinstance(n, ast.Attribute) and ast.unparse(n) in ('Condition.true', 'Condition.false'):
            return 'True' if n.attr == 'true' else 'False'
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'Piecewise':
            if any(key.arg != 'otherwise' for key in n.keywords):
                raise Untranslated('unrecognized Piecewise option')
            pairs = ['{' + ','.join(map(convert, arg.elts)) + '}' for arg in n.args
                     if isinstance(arg, ast.Tuple) and len(arg.elts) == 2]
            if len(pairs) != len(n.args):
                raise Untranslated('unrecognized Piecewise branches')
            default = convert(n.keywords[0].value) if n.keywords else 'Undefined'
            return 'Piecewise[{' + ','.join(pairs) + '},' + default + ']'
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.BitAnd, ast.BitOr)):
            return ('And' if isinstance(n.op, ast.BitAnd) else 'Or') + '[' + convert(n.left) + ',' + convert(n.right) + ']'
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Invert):
            return 'Not[' + convert(n.operand) + ']'
        raw = ast.unparse(n)
        if 'Piecewise' not in raw and not (local_guards and '.assume(' in raw):
            return condition(raw)
        # Translate nested partitions and guards before handing the scalar
        # syntax to the ordinary converter. The placeholders are inert.
        parts = {}
        occupied = {part.id for part in ast.walk(n) if isinstance(part, ast.Name)}

        class NestedBranches(ast.NodeTransformer):
            def visit_Call(self, call):
                if held_call(call):
                    name = 'verinAuditBranch'
                    while name in occupied:
                        name += 'X'
                    occupied.add(name)
                    parts[name] = convert(call)
                    return ast.copy_location(ast.Name(id=name, ctx=ast.Load()), call)
                return self.generic_visit(call)

        translated = condition(ast.unparse(NestedBranches().visit(n)))
        if parts:
            translated = re.sub(r'\b(?:' + '|'.join(parts) + r')\b',
                                lambda m: f'({parts[m[0]]})', translated)
        return translated

    return wolfram_expression(convert(node), held=True)


def literal_number(text):
    """Read only exact numeric print forms accepted by the literal audit."""
    text = text.strip()
    if numeric := EXACT_STRING.fullmatch(text):
        p, q = numeric[1], numeric[2] or '1'
    elif numeric := re.fullmatch(r'Integer\(([+-]?[0-9]{1,4096})\)', text):
        p, q = numeric[1], '1'
    elif numeric := re.fullmatch(
        r'Rational(?:(\[)|\()([+-]?[0-9]{1,4096}),\s*([+-]?[0-9]{1,4096})(?(1)\]|\))', text
    ):
        p, q = numeric[2], numeric[3]
    else:
        return None
    return Fraction(int(p), int(q)) if int(q) else None


def literal_audit(source, expected, vr, mr):
    # No symbolic session round trip is necessary for closed literals. A
    # guarded, incomplete, non-literal, or unparsed result takes the usual
    # audit path; in particular the equality below can never hide a pole.
    result = vr.get('simplify') or {}
    if not result.get('complete') or result.get('conditions') != []:
        return None
    values = [literal_number(s or '') for s in (source, expected, result.get('value'), mr.get('result'))]
    if any(v is None for v in values):
        return None
    return {name: dict(status='value-equal' if value == values[0] else 'wrong-value', probes=1, size=1)
            for name, value in zip(('reference', 'verin', 'mathematica'), values[1:])}


def audits(session, form, source, expected, vr, mr):
    if checked := literal_audit(source, expected, vr, mr):
        return checked
    targets = {}
    if expected is not None:
        targets['reference'] = wolfram_expression(expected, held=True), 'HoldComplete[{}]'
    if mr.get('result') and mr['result'] not in ('$Aborted', '$Failed'):
        targets['mathematica'] = wolfram_expression(mr['result'], held=True), 'HoldComplete[{}]'
    result = vr.get('simplify', {}) or {}
    if result.get('complete'):
        try:
            if '.assume(' not in result['value'] and not any('.assume(' in s for s in result['conditions']):
                targets['verin'] = native_result(result['value']), held_conditions(result['conditions'])
        except (KeyError, ValueError, SyntaxError):
            pass
    calls = ','.join(f'"{name}" -> suiteAudit[suiteHeld, {value}, {guards}, suiteAssumptions, suitePoints]'
                     for name, (value, guards) in targets.items())
    checks = exchange(session, CHECK + AUDIT + f'''
        suiteHeld = {wolfram_expression(source, held=True)};
        suiteAssumptions = {form.assumptions()};
        suitePoints = Select[{form.probe_rules()}, TrueQ[Quiet[suiteAssumptions /. #]] &];
        verinEmit[TimeConstrained[<|{calls}|>, 8, <|"audit" -> "timeout"|>]];
    ''', LIMIT)
    if expected is None:
        checks['reference'] = {'status': 'untranslated'}
    return checks


def rank(rows):
    correctness, quality, timing = [], [], []
    coverage = Counter()
    for source in rows:
        # A saved rank can be audited again. Its old annotations cannot
        # contribute to the new ranks, even when an answer no longer checks.
        row = {k: v for k, v in source.items() if k not in ('size_gap', 'mathematica_loss_ms')}
        checks = row.get('checks', {})
        v = checks.get('verin', {})
        coverage[row['strategy'], row.get('detail') or v.get('status', 'no-verified-verin-answer')] += 1
        if v.get('status') in ('wrong-value', 'lost-domain', 'extended-domain'):
            correctness.append(row)
        if v.get('status') != 'value-equal':
            continue
        oracles = [(name, value['size']) for name, value in checks.items()
                   if name != 'verin' and isinstance(value, dict) and value.get('status') == 'value-equal']
        if not oracles:
            continue
        row['size_gap'] = v['size'] - min(size for _, size in oracles)
        if row['size_gap'] > 0:
            quality.append(row)
        samples = row['mathematica'].get('samples', [])
        v_ns = row['verin'].get('wall_nanoseconds', [])
        # Timings are only directly comparable for the paired general
        # simplifiers, on equal verified answers without a sampled hole.
        if ('mathematica', v['size']) in oracles and v_ns and samples and not samples[0]['aborted']:
            row['mathematica_loss_ms'] = statistics.median(v_ns) / 1e6 - 1e3 * samples[0]['seconds']
            timing.append(row)
    timing.sort(key=lambda r: -r['mathematica_loss_ms'])
    return dict(timing=timing, coverage=[dict(strategy=s, outcome=o, count=n) for (s, o), n in sorted(coverage.items())],
                correctness=correctness, quality=sorted(quality, key=lambda r: -r['size_gap']),
                clock=[r for r in timing if r['mathematica_loss_ms'] > 0])


def lines(path):
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path, 'rt', encoding='utf-8') as stream:
        for line in stream:
            yield json.loads(line)


def call_id(row):
    return hashlib.sha256(json.dumps([row['site'], row['test'], row['ordinal'], row['implementation']],
                                     sort_keys=True).encode()).hexdigest()[:24]


def replay(args, references, output):
    already = set()
    by_problem = {}
    if output.exists():
        previous = list(lines(output))
        if not previous or previous[0] != references:
            raise ValueError('cannot resume with different inputs, revision or strategies')
        already = {(row['id'], row['strategy']) for row in previous[1:]}
        by_problem = {row['problem']: row for row in previous[1:]
                      if 'problem' in row and 'reused_from' not in row}
    with kernel.Session() as session, output.open('a', buffering=1, encoding='utf-8') as out:
        if not output.stat().st_size:
            out.write(json.dumps(references) + '\n')
        pending = {}
        trial = 0

        def write(completed):
            out.write(json.dumps(completed) + '\n')

        def flush_literals():
            nonlocal trial
            if not pending:
                return
            jobs = list(pending.items())
            requests = [job[0] for _, job in jobs]
            problems = [(job[2], job[0]['strategy']) for _, job in jobs]
            with kernel.measurement(args.load):
                if trial % 2:
                    mr = measure_literal_batch(session, problems)
                    vr = verin.run_many(requests, LIMIT, args.sweep)
                else:
                    vr = verin.run_many(requests, LIMIT, args.sweep)
                    mr = measure_literal_batch(session, problems)
                trial += 1
                for i, (key, (request, form, source, expected, bases)) in enumerate(jobs):
                    native = vr[i] if vr is not None else verin.run(request, LIMIT, args.sweep)
                    wolfram = mr[i] if mr is not None else measure_wolfram(session, source, form, request['strategy'])
                    checks = audits(session, form, source, expected, native, wolfram)
                    completed = bases[0] | dict(problem=key, status='compared', verin=native,
                                                mathematica=wolfram, checks=checks)
                    by_problem[key] = completed
                    write(completed)
                    for base in bases[1:]:
                        write(completed | base | dict(reused_from=completed['id']))
            pending.clear()

        for row in lines(args.references):
            if row['kind'] != 'call' or args.only and not any(s in row['site'] for s in args.only):
                continue
            ident = call_id(row)
            for i, strategy in enumerate(args.strategy):
                if (ident, strategy) in already:
                    continue
                base = dict(id=ident, strategy=strategy, site=row['site'], test=row['test'],
                            reference_ns=row['wall_ns'], operation=row['operation'])
                try:
                    form, expression, source, expected = challenge(row)
                except Untranslated as exc:
                    completed = base | {'status': 'untranslated', 'detail': str(exc)}
                else:
                    request = dict(operation='simplify', expressions=[expression], repeats=1,
                                   warm_up=False, strategy=strategy, budget_ms=9800,
                                   functions=list(form.functions.values()),
                                   symbol_domains={x: domain(a) for x, a in form.symbols.values()})
                    # Calls with identical replay inputs and references still
                    # get a row each; measure the shared challenge only once.
                    key = hashlib.sha256(json.dumps([request, source, expected, form.assumptions(),
                                                     form.probe_rules()], sort_keys=True).encode()).hexdigest()
                    previous = by_problem.get(key)
                    if (previous is None and row['args'][0]['type'] == 'str'
                            and literal_number(expected or '') is not None):
                        if key in pending:
                            pending[key][-1].append(base)
                        else:
                            pending[key] = (request, form, source, expected, [base])
                        if len(pending) >= 128:
                            flush_literals()
                        continue
                    if previous is None:
                        with kernel.measurement(args.load):
                            if (int(ident[-1], 16) + i) % 2:
                                mr = measure_wolfram(session, source, form, strategy)
                                vr = verin.run(request, LIMIT, args.sweep)
                            else:
                                vr = verin.run(request, LIMIT, args.sweep)
                                mr = measure_wolfram(session, source, form, strategy)
                            checks = audits(session, form, source, expected, vr, mr)
                        completed = base | dict(problem=key, status='compared', verin=vr,
                                                mathematica=mr, checks=checks)
                        by_problem[key] = completed
                    else:
                        completed = previous | base | dict(reused_from=previous['id'])
                write(completed)
        flush_literals()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('references', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--sweep', type=Path, default=verin.EXECUTABLE)
    parser.add_argument('--revision', default='HEAD')
    parser.add_argument('--only', action='append', default=[])
    parser.add_argument('--strategy', choices=MODES, action='append')
    parser.add_argument('--load', type=float, default=8)
    parser.add_argument('--rank-only', action='store_true')
    args = parser.parse_args()
    args.strategy = args.strategy or list(MODES)
    if not args.rank_only:
        revision = subprocess.check_output(['git', 'rev-parse', args.revision], cwd=ROOT, text=True).strip()
        with args.references.open('rb') as stream:
            digest = hashlib.file_digest(stream, 'sha256').hexdigest()
        replay(args, dict(kind='run', references_sha256=digest, strategies=args.strategy,
                          revision=revision, cap_s=LIMIT, only=args.only), args.output)
    rows = list(lines(args.output))
    args.output.with_suffix('.rank.json').write_text(json.dumps(rank(rows[1:]), indent=2) + '\n')


if __name__ == '__main__':
    main()
