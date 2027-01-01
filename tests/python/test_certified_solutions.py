"""From an equation to an answer that Lean has checked, through the public interface.

These tests start Lean, so they belong to the slow tier (`just/python.py test -m slow
-k certified_solutions`). They need Verin's Lean project built, in `lean/` or where
`VERIN_LEAN_PROJECT` says, and fail without it: a skipped test would look like a proof."""

import os
from pathlib import Path

import pytest

import verin as v

pytestmark = pytest.mark.slow

PARSE = v.Expression.parse


@pytest.fixture(autouse=True)
def lean_project(monkeypatch):
    default = Path(__file__).resolve().parents[2] / "lean"
    project = Path(os.environ.get("VERIN_LEAN_PROJECT") or default)
    if not (project / ".lake/packages/mathlib/.lake/build").is_dir():
        pytest.fail(
            f"these tests need Lean: {project} has no built Mathlib; run `lake build` in Verin's "
            "`lean/` folder, or set VERIN_LEAN_PROJECT to a built copy of it"
        )
    monkeypatch.setenv("VERIN_LEAN_PROJECT", str(project))


def certify(operation, minimum="lean_certified"):
    with v.settings(recording=True, minimum_evidence=minimum) as scope:
        answer = operation()
        certificate, level = scope.recording.certify(answer)
    return answer, certificate, level


@pytest.mark.parametrize(
    ("equation", "answer"),
    [
        ("x^2 - 5*x + 6", "FiniteSet(2, 3)"),
        ("x^2 - 2", "FiniteSet(-√2, √2)"),
        ("x^2 - x - 1", "FiniteSet(-√5/2 + 1/2, √5/2 + 1/2)"),
        ("x^2 + 1", "FiniteSet(-ⅈ, ⅈ)"),
        ("x^2 + x + 1", "FiniteSet(-ⅈ·√3/2 - 1/2, ⅈ·√3/2 - 1/2)"),
        ("a*x - 1", "Piecewise((FiniteSet(1/a), a ≠ 0), (FiniteSet(), a = 0))"),
        (
            "a*x^2 + b*x + c",
            "Piecewise((FiniteSet(-b/(2·a)), a ≠ 0 ∧ -4·a·c + b² = 0), "
            "(FiniteSet((-b - √(-4·a·c + b²))/(2·a), (-b + √(-4·a·c + b²))/(2·a)), "
            "a ≠ 0 ∧ -4·a·c + b² ≠ 0), "
            "(FiniteSet(-c/b), a = 0 ∧ b ≠ 0), "
            "(ImageSet(x, x), b = 0 ∧ a = 0 ∧ c = 0), "
            "(FiniteSet(), b = 0 ∧ a = 0 ∧ c ≠ 0))",
        ),
    ],
)
def test_solving_an_equation_gives_a_certified_answer(equation, answer):
    solution, certificate, level = certify(lambda: PARSE(equation).solve(v.Symbol("x")))
    assert level == "lean_certified"
    assert str(solution).endswith(f"(x,), {answer})")
    # The certificate is about this equation and this answer.
    assert certificate.kind == "solution_set"
    assert certificate.payload[0] == PARSE(equation)
    assert certificate.payload[2] == solution


def test_factoring_gives_a_certified_answer():
    factored, _, level = certify(lambda: PARSE("x^2 - 5*x + 6").factor())
    assert level == "lean_certified"
    assert factored == PARSE("(x - 2)*(x - 3)")


@pytest.mark.parametrize("equation", ["(x - 1)*(cos(x) - x)", "x^2*(exp(x) + x)"])
def test_found_solutions_without_a_proof_that_there_are_no_others(equation):
    solve = lambda: PARSE(equation).solve(v.Symbol("x"))
    assert not solve().is_complete
    with pytest.raises(v.errors.InsufficientEvidence) as error:
        certify(solve)
    message = str(error.value)
    assert "every listed value is a solution" in message
    assert "not that the list is complete" in message
    # A weaker minimum does not turn the partial proof into a certificate.
    with v.settings(recording=True) as scope:
        answer = solve()
        assert scope.recording.certify(answer)[1] not in ("lean_certified", "verin_proved")


@pytest.mark.parametrize("equation", ["cos(x) - x", "x^3 + a*x + 1"])
def test_an_unsolved_equation_is_not_certified(equation):
    with pytest.raises(v.errors.InsufficientEvidence):
        certify(lambda: PARSE(equation).solve(v.Symbol("x")))


@pytest.mark.parametrize(
    "answer",
    [
        "FiniteSet(2, 4)",  # 4 is no root
        "FiniteSet(2)",  # 3 is missing
        "FiniteSet(2, 3, 4)",
        "FiniteSet()",
    ],
)
def test_an_answer_that_verin_did_not_compute_is_not_certified(answer):
    forged = PARSE(f"solution((x^2 - 5*x + 6 = 0,), (x,), {answer})")
    with v.settings(recording=True, minimum_evidence="lean_certified") as scope:
        PARSE("x^2 - 5*x + 6").solve(v.Symbol("x"))
        with pytest.raises(v.errors.VerinError):
            scope.recording.certify(forged)
