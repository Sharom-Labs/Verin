"""The Python binding surface: the end-to-end slice, round trips through
repr, operators, the generic entry point, and exception mapping. Math is
tested in Rust; this file only tests what the binding adds."""

from fractions import Fraction

import pytest

from verin import (
    Decorations,
    Expression,
    Float,
    Integer,
    Rational,
    Symbol,
    UndecidableComparison,
    Undefined,
    exact,
    infinity,
    UnknownName,
    _verin,
)
from verin.errors import VerinError, MathematicalError, UsageError

x = Symbol("x")
y = Symbol("y")
i = Expression.parse("ⅈ")


def test_x_over_x_prints_one_where_x_is_nonzero(capsys):
    quotient = x / x
    result = quotient.print()
    assert capsys.readouterr().out == "1  (x ≠ 0)\n"
    assert result is quotient


@pytest.mark.parametrize(("form", "expected"), [("code", "x/2"), ("pretty", "x\n─\n2"), ("pretty_ascii", "x\n-\n2")])
def test_print_takes_a_form(form, expected, capsys):
    # See docs/design/printing-and-parsing.md, "Examples by binding".
    e = Expression.parse("x/2")
    assert Expression.parse(str(e)) == e
    assert e.print(form) is e
    assert capsys.readouterr().out == expected + "\n"
    assert e.to_text(form) == expected


def test_notebook_display_wraps_latex_without_changing_the_plain_forms():
    e = x / 2
    assert e._repr_latex_() == e._repr_markdown_() == "$$\n" + e.to_latex() + "\n$$"
    assert Expression.parse(str(e)) == e
    assert eval(repr(e), {"x": x}) == e


def test_a_misspelled_form_raises_with_a_suggestion():
    with pytest.raises(UnknownName) as raised:
        x.print("lates")
    assert raised.value.suggestions == ["latex"]


@pytest.mark.parametrize(
    "expression",
    [
        x + 2 * y,
        x**3 - y / 2,
        1 / (x + 1),
        1 / (2 * x * y),
        -x,
        Rational(3, 4) * x ** Rational(1, 2),
        2**x,
        Integer(5),
        Rational(-1, 2),
        (x * y) ** 2,
        Integer(2**100) * x,
    ],
    ids=repr,
)
def test_eval_of_repr_gives_the_expression_back(expression):
    names = {"x": x, "y": y, "Integer": Integer, "Rational": Rational}
    assert eval(repr(expression), names) == expression


@pytest.mark.parametrize("case", ["head", "constant", "constructor", "domain", "function"])
def test_repr_distinguishes_workspace_symbols_from_public_names(case):
    from verin import Function, Workspace, cos

    with Workspace():
        pi = Expression.parse("pi")
        reals = Expression.parse("Reals")
        t = Symbol("t")
        if case == "head":
            expression = cos(Symbol("cos"))
        elif case == "constant":
            expression = pi + Symbol("pi")
        elif case == "constructor":
            expression = cos(Symbol("Symbol"))
        elif case == "domain":
            expression = cos(Symbol("cos", domain=reals))
        else:
            f = Function("cos", arity=1, codomain=reals)
            expression = cos(t) + f(t)
        names = dict(Symbol=Symbol, Function=Function, Reals=reals, cos=cos, pi=pi, t=t)
        assert eval(repr(expression), names) == expression


@pytest.mark.parametrize("text", ["(t ↦ t^hold(2))", "(t ↦ hold(-2) + t)"])
def test_repr_rebuilds_values_that_need_math_text(text):
    expression = Expression.parse(text)
    assert eval(repr(expression), {"Expression": Expression, "x": x}) == expression


@pytest.mark.parametrize("name", ["pi", "π", "cos", "I", "ⅈ", "ℝ", "∞", "α", "x₁", "f′", "x̂", "1", "net mass", ""])
def test_repr_preserves_a_symbol_in_inert_math_text(name):
    s = Symbol(name)
    expression = (1 / (x**5 - x - s)).integrate(x).evaluate()
    assert eval(repr(expression), {"Expression": Expression}) == expression


@pytest.mark.parametrize("form", ["pretty", "pretty_ascii"])
def test_pretty_power_groups_a_fraction_base(form):
    lines = (Rational(1, 2)**x).to_text(form).splitlines()
    assert lines[0].strip() == "x"
    assert all(line.lstrip()[0] in "⎛⎜⎝(/|\\" for line in lines[1:])


@pytest.mark.parametrize("symbol,constant,latex", [("i", "I", r"\mathrm{i}"), ("e", "E", r"\mathrm{e}")])
def test_latex_distinguishes_constants_and_symbols(symbol, constant, latex):
    assert Symbol(symbol).to_latex() == symbol
    assert Expression.parse(constant).to_latex() == latex


def test_repr_rebuilds_finite_sets_with_their_constructor():
    from verin import FiniteSet

    expression = Expression.parse("FiniteSet(x, 2)")
    assert eval(repr(expression), {"FiniteSet": FiniteSet, "x": x}) == expression


def test_anonymous_operator_round_trips_through_math_text():
    from verin import Operator

    sin = Expression.parse("sin")
    operator = Operator.from_formula(lambda f: f)
    for value in (operator, operator * operator):
        rebuilt = Expression.parse(str(value))
        assert rebuilt == value
        assert rebuilt(sin) == sin


def test_equality_is_structural_and_hashing_agrees():
    assert Symbol("x") == x
    assert hash(Symbol("x")) == hash(x)
    assert x != y
    assert len({x + y, y + x}) == 1


@pytest.mark.parametrize(
    ("expression", "number"),
    [
        (Integer(2**100 + 1), 2**100 + 1),
        (Rational(-1, 2), Fraction(-1, 2)),
        (exact("0.125"), 0.125),
        (Float(0.1, bits=53, read_as="stored"), 0.1),
        (Float(5e-324, bits=53, read_as="stored"), 5e-324),
        (Float(Integer(2**1000), bits=53), 2**1000),
        (1 + Rational(1, 2) * i, complex(1, 0.5)),
        (-infinity, -float("inf")),
    ],
)
def test_native_numbers_compare_and_hash_by_exact_value(expression, number):
    assert expression == number and number == expression
    assert not (expression != number or number != expression)
    assert hash(expression) == hash(number)
    assert {expression: "value"}[number] == "value"


def test_native_numbers_do_not_round_when_comparing_to_a_host_number():
    assert exact("0.1") != 0.1
    assert 2**100 != Integer(2**100 + 1)
    assert Rational(1, 10) + i != complex(0.1, 1)
    assert Integer(1) != float("nan")


def test_symbolic_comparisons_to_host_numbers_require_a_decision():
    assert Expression.parse("pi") != 0  # Facts can prove inequality.
    assert x != Integer(0)  # Expression comparisons remain structural.
    with pytest.raises(UndecidableComparison, match=r"always\("):
        x == 0
    with pytest.raises(UndecidableComparison):
        0 != x
    with pytest.raises(UndecidableComparison):
        x in [0, 1]


def test_operators_accept_python_ints_on_either_side():
    assert 2 + x == x + 2
    assert 3 * x == x * 3
    assert 1 - x == -x + 1
    assert 2 / x == 2 * x**-1
    assert 2**x == Integer(2) ** x


def test_other_python_values_are_not_operands():
    with pytest.raises(TypeError):
        x + "1"
    with pytest.raises(TypeError):
        x + True
    with pytest.raises(TypeError):
        x < "1"


def test_generated_methods_reach_the_engine():
    assert x.simplify() == x
    assert x.equal_to(2) == _verin.call("equal_to", x, Integer(2))
    assert str(x.equal_to(2)) == "x = 2"
    assert x.to_text("code") == "x"


def test_the_generic_entry_point_converts_python_values():
    assert _verin.call("equal_to", x, 2) == x.equal_to(Integer(2))
    with pytest.raises(TypeError):
        _verin.call("simplify", object())


def test_to_latex():
    assert (x**2).to_latex() == "x^{2}"


def test_decorations_are_part_of_identity():
    hat = Symbol("x", decorations=Decorations(over="hat"))
    assert hat != x
    assert hat == Symbol("x", decorations=Decorations(over=("hat",)))


def test_a_misspelled_mark_raises_with_a_suggestion():
    with pytest.raises(UnknownName) as raised:
        Symbol("x", decorations=Decorations(over="hatt"))
    assert raised.value.suggestions == ["hat"]
    # Characters of more than one byte.
    for unknown in ("→", "hé"):
        with pytest.raises(UnknownName):
            Symbol("x", decorations=Decorations(over=unknown))


def test_division_by_zero_is_undefined():
    with pytest.raises(Undefined) as raised:
        Rational(1, 0)
    error = raised.value
    assert isinstance(error, MathematicalError)
    assert isinstance(error, VerinError)
    assert isinstance(error, ArithmeticError)
    assert isinstance(error, ValueError)
    assert isinstance(error.condition, Expression)


def test_an_unknown_operation_suggests_the_closest_name():
    with pytest.raises(UnknownName) as raised:
        _verin.call("simplfy", x)
    error = raised.value
    assert error.name == "simplfy"
    assert error.suggestions == ["simplify"]
    assert isinstance(error, UsageError)
    assert isinstance(error, ValueError)
    assert isinstance(error, LookupError)


@pytest.mark.parametrize("case", ["exact", "guard", "function", "matrix", "operator"])
def test_to_python_rebuilds_the_value_in_a_fresh_namespace_and_workspace(case):
    from verin import Function, Matrix, Operator, Reals, Workspace

    def sample():
        # Python keywords and constructor names are ordinary symbol names;
        # neither can shadow the generated script's names.
        t = Symbol("class", decorations=Decorations(over="hat"), domain=Reals)
        integer = Symbol("Integer")
        if case == "exact":
            return t**2 + Rational(5, 7) * integer
        if case == "guard":
            return integer / integer
        if case == "function":
            f = Function("f", arity=1, codomain=Reals)
            return f(t) + Expression.parse("sin")(t)
        if case == "matrix":
            return Matrix([[1, 2], [3, 4]]).inverse()
        return Operator.from_formula("shift", lambda f: f + t)

    with Workspace():
        original = sample()
        source = original.to_python()
        assert not original.is_deferred
    with Workspace():
        names = {}
        exec(source, names)
        rebuilt = names["result"]
        assert isinstance(rebuilt, Expression)
        assert not rebuilt.is_deferred
        assert rebuilt == sample()


@pytest.mark.parametrize("label", ["z", "界", "界界", "界界界"])
def test_pretty_matrix_aligns_columns_in_terminal_cells(label):
    from unicodedata import combining, east_asian_width
    from verin import Matrix

    wide = Symbol(label, decorations=Decorations(over="hat"))
    rendered = Matrix([[wide / 2, 5], [x, 7]]).to_text("pretty")
    # Independently count the display columns occupied before the right
    # bracket. The wide character spans two columns; the hat spans none.
    def columns(text):
        return sum(0 if combining(c) else 2 if east_asian_width(c) in {"F", "W"} else 1 for c in text)

    top, bar, bottom, last = rendered.splitlines()
    assert wide.to_text() in top and "2" in bottom
    assert "─" * columns(wide.to_text()) in bar
    assert "5" in bar and "x" in last and "7" in last
    assert len({columns(row) for row in (top, bar, bottom, last)}) == 1
    assert columns(bar[: bar.index("5")]) == columns(last[: last.index("7")])


@pytest.mark.parametrize(("form", "corner", "rule", "root"), [
    ("pretty", "┌", "─", "√"), ("pretty_ascii", "+", "-", "\\"),
])
@pytest.mark.parametrize(("degree", "index"), [(2, ""), (3, "3"), (5, "5")])
def test_pretty_radical_preserves_its_index_and_entire_radicand(degree, index, form, corner, rule, root):
    e = (x + 1) ** Rational(1, degree)
    roof, base = e.to_text(form).splitlines()
    assert roof == index + corner + rule * len("x + 1")
    assert base == " " * len(index) + root + "x + 1"
    assert Expression.parse(str(e)) == e


def test_ascii_pretty_measures_translated_names_before_aligning():
    from verin import Matrix

    indexed = Symbol("alpha_1")
    wide = Symbol("界")
    value = Matrix([[indexed / 2, 5], [wide, 7]])
    ascii_text = value.to_text("pretty_ascii")
    assert ascii_text.isascii()
    assert not value.to_text("pretty").isascii()
    top, bar, bottom, last = ascii_text.splitlines()
    assert "alpha_1" in top and "-------" in bar and "2" in bottom
    assert r"\u{754c}" in last
    assert bar.rindex("5") == last.rindex("7")


def test_notebook_treats_newlines_and_angle_brackets_in_names_as_math_text():
    e = Symbol("note\n\n<tag>")
    assert e._repr_markdown_().splitlines() == [
        "$$",
        r"\mathit{note\mathtt{\backslash n}\mathtt{\backslash n}\lt{}tag\gt{}}",
        "$$",
    ]


def test_pretty_definite_integral_labels_its_endpoints_and_differential():
    b = Symbol("b")
    integral = (x**x).integrate(x, over=(0, b))
    top, middle, bottom = integral.to_text("pretty").splitlines()
    assert top.lstrip().startswith("b")
    assert "∫" in middle and middle.rstrip().endswith("dx")
    assert bottom.lstrip().startswith("0")


@pytest.mark.slow
def test_deep_input_on_a_worker_raises_and_releases_its_workspace():
    from concurrent.futures import ThreadPoolExecutor

    from verin import Expression, InvalidArgument, Symbol, Workspace, sin

    def exercise():
        with Workspace():
            with pytest.raises(InvalidArgument, match="nesting"):
                Expression.parse("sin(" * 21_000 + "x" + ")" * 21_000)
            e = Symbol("x")
            with pytest.raises(InvalidArgument, match="nesting"):
                for _ in range(21_000):
                    e = sin(e)
            assert str(Expression.parse("2 + 3")) == "5"

    with ThreadPoolExecutor(max_workers=1) as worker:
        worker.submit(exercise).result()


def test_cyclic_or_too_deep_arguments_are_rejected_before_dispatch():
    from verin import Matrix, Symbol

    items = []
    items.append(items)
    with pytest.raises(TypeError, match="nest too deeply"):
        Matrix(items)
    mapping = {}
    mapping[1] = mapping
    with pytest.raises(TypeError, match="nest too deeply"):
        Symbol("x").substitute(mapping)
    nested = 1
    for _ in range(257):
        nested = [nested]
    with pytest.raises(TypeError, match="nest too deeply"):
        Matrix(nested)


def test_repr_recreates_introduced_symbols_without_caller_names():
    import verin as v

    general = v.sin(y).equal_to(0).solve(y).general_solution
    solution = (v.cos(x) - general).equal_to(0).solve(x)
    # The matrix exercises the ordinary code printer, not the solution head.
    for original in (solution, v.Matrix([[general], [general]])):
        assert eval(repr(original), vars(v)) == original


def test_latex_distinguishes_a_symbol_named_pi_from_the_constant():
    constant = Expression.parse("pi")
    symbol = Symbol("pi")
    assert constant.to_latex() == r"\pi"
    assert symbol.to_latex() == r"\mathit{pi}"
    rendered = (constant * symbol).to_latex()
    assert r"\pi" in rendered and r"\mathit{pi}" in rendered
