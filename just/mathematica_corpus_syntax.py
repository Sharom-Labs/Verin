"""Restricted Wolfram input grammar for untrusted corpus snippets.

Only the generated syntax is sent to the kernel. Bare names are encoded as
fresh symbolic variables; source cannot name a file, context or evaluator hook.
"""

import re
from dataclasses import dataclass


OPERATIONS = frozenset('''Simplify FullSimplify Refine Expand ExpandAll Factor FactorTerms
    Together Cancel Apart Integrate D Solve Reduce NSolve DSolve Series Limit Sum
    Product Eigenvalues Eigenvectors Eigensystem CharacteristicPolynomial Det
    MatrixRank Inverse LinearSolve NullSpace GroebnerBasis PolynomialReduce'''.split())
FUNCTIONS = frozenset('''Sin Cos Tan Cot Sec Csc ArcSin ArcCos ArcTan Sinh Cosh Tanh
    ArcSinh ArcCosh ArcTanh Exp Log Sqrt Abs Sign Floor Ceiling Min Max Erf Erfc
    Gamma Beta Zeta PolyLog Hypergeometric2F1 BesselJ BesselY BesselI BesselK
    LegendreP LegendreQ ChebyshevT ChebyshevU HermiteH LaguerreL Re Im Conjugate
    Binomial Factorial Rational Plus Times Power Equal Unequal Less Greater
    LessEqual GreaterEqual And Or Not List Rule Element'''.split())
CONSTANTS = frozenset('''Pi E I Infinity ComplexInfinity Indeterminate True False
    Reals Complexes Integers Rationals PositiveIntegers Assumptions Direction
    GenerateConditions PrincipalValue'''.split())
ANSWER_CONSTANTS = frozenset({"EulerGamma", "Catalan", "GoldenRatio"})
ANSWER_HEADS = frozenset({"SeriesData", "DirectedInfinity", "ConditionalExpression", "Piecewise", "Identity",
                          "EllipticE", "EllipticK", "ProductLog", "Erfi", "ArcCot", "Arg", "LogIntegral",
                          "PolyGamma", "BetaRegularized", "Pochhammer", "ExpIntegralEi", "NotElement",
                          "HypergeometricPFQ", "CosIntegral", "SinIntegral", "QPolyGamma",
                          "EllipticF", "HurwitzZeta"})
TOKEN = re.compile(r"\s+|[A-Za-z][A-Za-z0-9]*|[0-9]+|==|!=|<=|>=|&&|\|\||->|#1|[+*/^()\[\]{},<>!&\-']")
DECIMAL_TOKEN = re.compile(r"(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:\*\^[+-]?[0-9]+)?")
PRECEDENCE = {"->": 1, "||": 2, "&&": 3, "==": 4, "!=": 4, "<": 4,
              "<=": 4, ">": 4, ">=": 4, "+": 5, "-": 5, "*": 6, "/": 6, "^": 8}
RELATIONS = frozenset({"==", "!=", "<", "<=", ">", ">="})


class UnsupportedSyntax(ValueError):
    pass


@dataclass(frozen=True)
class Expr:
    name: str
    kind: str = "symbol"
    args: tuple["Expr", ...] = ()


def strip_comments(source):
    """Strip Wolfram comments, including nested comments, without joining tokens."""
    last = depth = 0
    parts = []
    for match in re.finditer(r"\(\*|\*\)", source):
        pos = match.start()
        if match[0] == "(*":
            if not depth:
                parts.append(source[last:pos])
            depth += 1
        elif depth:
            depth -= 1
            if not depth:
                parts.append(" ")
                last = match.end()
        else:
            raise UnsupportedSyntax("unmatched comment close")
    if depth:
        raise UnsupportedSyntax("unclosed comment")
    parts.append(source[last:])
    return "".join(parts)


def tokenize(source, *, answer=False, decimal_answer=False):
    if len(source) > 8192:
        raise UnsupportedSyntax("input too long")
    source = strip_comments(source)
    tokens, cursor = [], 0
    while cursor < len(source):
        match = (DECIMAL_TOKEN.match(source, cursor) if decimal_answer else None) or TOKEN.match(source, cursor)
        if not match:
            raise UnsupportedSyntax("unsupported token")
        if not match[0].isspace():
            tokens.append(match[0])
        cursor = match.end()
    if len(tokens) > (4096 if answer else 1024):
        raise UnsupportedSyntax("too many tokens")
    return tokens


class Parser:
    def __init__(self, tokens, answer):
        self.answer = answer
        self.tokens = iter(tokens)
        self.token = next(self.tokens, "")

    def take(self, wanted=None):
        token = self.token
        if wanted is not None and token != wanted:
            raise UnsupportedSyntax("unbalanced or malformed input")
        self.token = next(self.tokens, "")
        return token

    def args(self, end):
        args = []
        if self.token != end:
            args.append(self.expression())
            while self.token == ",":
                self.take()
                args.append(self.expression())
        self.take(end)
        return tuple(args)

    def primary(self):
        token = self.take()
        if token == '#1' and self.answer:
            return Expr(token, 'slot')
        if token == '!' and self.answer:
            return Expr('Not', 'call', (self.expression(4),))
        if token == 'Root' and self.answer and self.token == '[':
            self.take('[')
            polynomial = self.expression()
            self.take('&')
            self.take(',')
            index = self.primary()
            tail = ()
            if self.token == ',':
                self.take(',')
                tail = (self.primary(),)
            self.take(']')
            if (index.kind != 'integer' or not 1 <= int(index.name) <= 1024
                    or any(node.kind != 'integer' or node.name != '0' for node in tail)):
                raise UnsupportedSyntax('unsupported root index')
            return Expr('Root', 'root', (polynomial, index, *tail))
        if token in {"-", "+"}:
            child = self.expression(7)
            return Expr("-", "prefix", (child,)) if token == "-" else child
        if token == "(":
            expr = self.expression()
            self.take(")")
            return expr
        if token == "{":
            return Expr("List", "call", self.args("}"))
        if (self.answer and ('.' in token or '*^' in token)
                and DECIMAL_TOKEN.fullmatch(token)):
            return Expr(token, 'decimal')
        if not token or not token[0].isalnum():
            raise UnsupportedSyntax("expected expression")
        if token[0].isdigit():
            if len(token) > 256:
                raise UnsupportedSyntax("integer literal too long")
            return Expr(token, "integer")
        order = 0
        while self.token == "'":
            self.take()
            order += 1
        if self.token == "[":
            self.take()
            args = self.args("]")
            if token == 'Inequality' and not order and self.answer:
                if len(args) < 3 or len(args) % 2 == 0 or any(
                    op.kind != 'symbol' or op.name not in {'Less', 'LessEqual', 'Greater', 'GreaterEqual'}
                    for op in args[1::2]
                ):
                    raise UnsupportedSyntax('invalid ordered comparison chain')
                return Expr('And', 'call', tuple(
                    Expr(op.name, 'call', (left, right))
                    for left, op, right in zip(args[::2], args[1::2], args[2::2])
                ))
            return Expr(token, "derivative", (Expr(str(order), "integer"), *args)) if order else Expr(token, "call", args)
        if order:
            raise UnsupportedSyntax("derivative without arguments")
        return Expr(token)

    def expression(self, minimum=1):
        expr = self.primary()
        while self.token:
            op = self.token
            if op == '!' and self.answer and minimum <= 9:
                self.take('!')
                expr = Expr('Factorial', 'call', (expr,))
                continue
            implicit = op == "(" or op[0].isalnum() or self.answer and op == "#1"
            if implicit:
                op = "*"
            precedence = PRECEDENCE.get(op, 0)
            if precedence < minimum:
                break
            if not implicit:
                self.take()
            right = self.expression(precedence if op == "^" else precedence + 1)
            if self.answer and op in {'&&', '||'}:
                # A finite Reduce result can be a long flat disjunction.
                # Do not charge it as deep syntax by making a left spine.
                items = [expr, right]
                while self.token == op:
                    self.take()
                    items.append(self.expression(precedence + 1))
                expr = Expr('And' if op == '&&' else 'Or', 'call', tuple(items))
                continue
            if op in RELATIONS and (expr.name in RELATIONS or right.name in RELATIONS):
                raise UnsupportedSyntax("chained relations are not supported")
            expr = Expr(op, "infix", (expr, right))
        return expr


def parse(source, *, answer=False, decimal_answer=False):
    parser = Parser(tokenize(source, answer=answer, decimal_answer=answer and decimal_answer), answer)
    try:
        expr = parser.expression()
    except RecursionError:
        raise UnsupportedSyntax("input too deeply nested") from None
    if parser.token:
        raise UnsupportedSyntax("expected one complete expression")
    return expr


def validate(expr, *, answer=False):
    """Only evaluated mathematical heads are accepted; symbolic ODE functions
    must be explicitly declared in the DSolve dependent-variable argument.
    """
    formal = set()
    if expr.name == "DSolve" and expr.kind == "call" and len(expr.args) >= 2:
        declared = expr.args[1]
        for f in declared.args if declared.name == "List" else (declared,):
            if f.kind == "symbol" or f.kind == "call" and all(x.kind == "symbol" for x in f.args):
                if f.name not in FUNCTIONS | CONSTANTS | OPERATIONS:
                    formal.add(f.name)
    allowed = FUNCTIONS | OPERATIONS | (ANSWER_HEADS if answer else set())
    stack = [(expr, 0, False)]
    while stack:
        node, depth, in_root = stack.pop()
        if depth > 48:
            raise UnsupportedSyntax("input too deeply nested")
        if node.kind == 'root':
            if not answer or in_root:
                raise UnsupportedSyntax('root outside the restricted answer grammar')
            stack.append((node.args[0], depth + 1, True))
            continue
        if node.kind == 'slot' and not in_root:
            raise UnsupportedSyntax('slot outside a root polynomial')
        if in_root:
            if node.kind == 'infix' and node.name not in '+-*/^' or node.kind not in {
                    'integer', 'slot', 'symbol', 'infix', 'prefix'}:
                raise UnsupportedSyntax('unsupported root polynomial')
            if node.kind == 'infix' and node.name == '^' and (
                    node.args[1].kind != 'integer' or int(node.args[1].name) > 1024):
                raise UnsupportedSyntax('unsupported root polynomial degree')
            if node.kind == 'infix' and node.name == '/' and node.args[1].kind != 'integer':
                raise UnsupportedSyntax('unsupported root polynomial denominator')
        if node.kind == "call" and node.name not in allowed | formal:
            raise UnsupportedSyntax("unrecognized function or external state")
        if node.kind == "derivative" and node.name not in formal:
            raise UnsupportedSyntax("undeclared dependent function")
        if node.kind == "symbol" and node.name in allowed:
            raise UnsupportedSyntax("bare operator is not an input variable")
        stack.extend((child, depth + 1, in_root) for child in node.args)
    return expr


def candidate(source):
    expr = parse(source)
    if expr.kind != "call" or expr.name not in OPERATIONS:
        raise UnsupportedSyntax("not a standalone symbolic operation")
    if not expr.args:
        raise UnsupportedSyntax("missing arguments")
    first = expr.args[0]
    if expr.name in {"Det", "Inverse", "MatrixRank", "Eigenvalues", "Eigenvectors", "Eigensystem",
                     "CharacteristicPolynomial", "LinearSolve", "NullSpace"} and first.name != "List":
        raise UnsupportedSyntax("matrix not supplied as data")
    if expr.name in {"Simplify", "FullSimplify", "Refine", "Expand", "ExpandAll", "Factor",
                     "FactorTerms", "Together", "Cancel", "Apart"} and first.kind == "symbol":
        raise UnsupportedSyntax("no expression supplied")
    return validate(expr)


def variable(name):
    # One injective namespace for source variables, including names such as
    # `r` or `tt` that would otherwise collide with the measurement harness.
    return "vc" + name.encode("ascii").hex()


def wolfram(expr, *, local_answer=False):
    def render(node):
        name = node.name
        if node.kind in {"integer", "slot"}:
            return name
        if node.kind == "symbol":
            if name in CONSTANTS or local_answer and name in ANSWER_CONSTANTS:
                return "System`" + name
            if local_answer and re.fullmatch(r"vc(?:[0-9a-f]{2})+", name):
                return "Global`" + name
            return "Global`" + variable(name)
        args = [render(child) for child in node.args]
        if node.kind == "infix":
            return f"({args[0]}{name}{args[1]})"
        if node.kind == "prefix":
            return f"(-{args[0]})"
        if node.kind == "root":
            return f"System`Root[({args[0]})&,{','.join(args[1:])}]"
        if node.kind == "derivative":
            return f"System`Derivative[{args[0]}][Global`{variable(name)}][{','.join(args[1:])}]"
        if name == "List":
            return "{" + ",".join(args) + "}"
        prefix = "System`" if name in OPERATIONS | FUNCTIONS | ANSWER_HEADS else "Global`"
        return prefix + (name if prefix == "System`" else variable(name)) + "[" + ",".join(args) + "]"
    return render(expr)
