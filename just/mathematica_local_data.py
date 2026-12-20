"""Read local benchmark data without evaluating Python or copying fixtures."""

import ast
import os
import re
from pathlib import Path


HEADS = {
    "Add": "Plus", "Mul": "Times", "Pow": "Power", "Integer": "Identity",
    "Rational": "Rational", "MutableDenseMatrix": "Identity",
    "ImmutableDenseMatrix": "Identity", "Matrix": "Identity", "sin": "Sin",
    "cos": "Cos", "tan": "Tan", "exp": "Exp", "log": "Log", "Abs": "RealAbs",
    "sign": "Sign", "sqrt": "Sqrt",
}


def encode(source: str, *, coordinates: bool = False) -> str:
    """Translate the data-only srepr subset shared with the Rust reader."""
    def walk(node):
        if isinstance(node, (ast.List, ast.Tuple)):
            return "{" + ",".join(map(walk, node.elts)) + "}"
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return str(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            if isinstance(node.operand, ast.Constant) and type(node.operand.value) is int:
                return str(-node.operand.value)
        if isinstance(node, ast.Call) and not node.keywords:
            if isinstance(node.func, ast.Name):
                head = node.func.id
                if head == "Symbol" and len(node.args) == 1 and isinstance(node.args[0], ast.Constant):
                    name = node.args[0].value
                    if isinstance(name, str) and re.fullmatch(r"[a-zA-Z][a-zA-Z_0-9]*", name):
                        return name.replace("_", "U")
                if head in HEADS:
                    return HEADS[head] + "[" + ",".join(map(walk, node.args)) + "]"
            if coordinates and isinstance(node.func, ast.Call) and not node.func.keywords:
                callee = node.func
                if isinstance(callee.func, ast.Name) and callee.func.id == "Function" and len(callee.args) == 1:
                    literal = callee.args[0]
                    if isinstance(literal, ast.Constant) and isinstance(literal.value, str):
                        if match := re.fullmatch(r"([qu])([0-5])", literal.value):
                            return "x" + str(int(match[2]) + (6 if match[1] == "u" else 0))
        raise ValueError("unsupported srepr data node: " + ast.dump(node)[:120])

    try:
        root = ast.parse(source.strip(), mode="eval").body
    except SyntaxError as error:
        raise ValueError("invalid srepr data") from error
    return walk(root)


def load(relative: str, *, coordinates: bool = False) -> str:
    root = os.environ.get("VERIN_SYMPY_BENCHMARKS")
    if not root:
        raise ValueError("set VERIN_SYMPY_BENCHMARKS to the local benchmark data checkout")
    try:
        source = (Path(root) / relative).read_text(encoding="utf-8")
    except OSError as error:
        raise ValueError(f"missing local benchmark fixture {relative}") from error
    return encode(source, coordinates=coordinates)
