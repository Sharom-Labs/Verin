"""``Solution`` and ``Case``: the accessors of what ``solve`` returns.

```python
from cedar import Symbol
x, a = Symbol("x"), Symbol("a")
(x**2 - 4).solve(x)             # FiniteSet(-2, 2); list(...) == [-2, 2]
(a*x - 1).solve(x).cases        # a ≠ 0: {1/a}, then a = 0: {}
```

Every accessor reads the solution in the engine; nothing is solved here.
"""

from cedar import _cedar
from cedar._cedar import Condition, Expression, Solution
from cedar.errors import InvalidArgument


def _values(solution: Expression) -> "list[object]":
    unknowns = _cedar.call("solution_unknowns", solution)
    rows = _cedar.call("solution_values", solution)
    if len(unknowns) == 1:
        return [row[0] for row in rows]
    return [dict(zip(unknowns, row)) for row in rows]


def _unique(solution: Expression) -> object:
    values = _values(solution)
    if len(values) != 1:
        raise InvalidArgument(
            f"there are {len(values)} solutions, not one; iterate over them or use .solution_set"
        )
    return values[0]


def _general(solution: Expression) -> object:
    pairs = _cedar.call("solution_general", solution)
    unknowns = _cedar.call("solution_unknowns", solution)
    if len(unknowns) == 1 and len(pairs) == 1:
        return pairs[0][1]
    return {unknown: value for unknown, value in pairs}


class _Answer:
    """The accessors a ``Solution`` and each of its ``Case``s share."""

    __slots__ = ()

    def _solution(self) -> Expression:
        raise NotImplementedError

    @property
    def solution(self) -> object:
        """The unique solution: a value for one unknown, else a dict. Raises
        with the actual count otherwise."""
        return _unique(self._solution())

    @property
    def solution_set(self) -> Expression:
        """The answer set, possibly infinite (a piecewise value of sets for
        cases)."""
        return _cedar.call("solution_set", self._solution())

    @property
    def general_solution(self) -> object:
        """The single family: a value for one unknown, else a dict whose keys
        are the solved unknowns."""
        return _general(self._solution())

    @property
    def free_unknowns(self) -> "tuple[Expression, ...]":
        """Your unknowns left free in a family."""
        return tuple(_cedar.call("solution_free_unknowns", self._solution()))

    @property
    def introduced_symbols(self) -> "tuple[Expression, ...]":
        """The solver's symbols a family ranges over (such as an integer
        ``n``)."""
        return tuple(_cedar.call("solution_introduced_symbols", self._solution()))

    @property
    def is_finite(self) -> "bool | None":
        """Whether there are finitely many solutions; ``None`` when unknown."""
        return _cedar.call("solution_is_finite", self._solution())

    @property
    def is_complete(self) -> bool:
        """Whether every solution was found: no part is the unevaluated
        ``solve(...)``."""
        return _cedar.call("is_complete", self._solution())

    def __len__(self) -> int:
        return len(_values(self._solution()))

    def __iter__(self):  # type: ignore[no-untyped-def]
        return iter(_values(self._solution()))

    def __getitem__(self, index: int) -> object:
        return _values(self._solution())[index]


class Case(_Answer):
    """One case of a ``Solution``: a condition on the parameters and the
    answer under it. You don't construct one yourself."""

    __slots__ = ("condition", "_alone")

    def __init__(self, condition: Condition, alone: Expression) -> None:
        self.condition = condition
        self._alone = alone

    def _solution(self) -> Expression:
        return self._alone

    def __repr__(self) -> str:
        return f"Case({self.condition}: {self.solution_set})"


def _cases(self: Solution) -> "list[Case]":
    """The cases, covering every parameter value without overlap."""
    return [Case(condition, alone) for condition, alone in _cedar.call("solution_cases", self)]


def _definedness(self: Solution) -> Condition:
    """Where the equations are defined (``y ≠ 0`` for ``(x + 1)/y = 0``)."""
    return _cedar.call("solution_definedness", self)


def _solve(self: Expression, *unknowns: Expression, method: str = "auto") -> Solution:
    """Every solution of this equation (a conjunction for a system, a bare
    expression meaning ``= 0``) for the unknowns; other symbols are
    parameters. With no unknowns, the expression's one symbol."""
    return _cedar.call("solve", self, list(unknowns), method)


for _name in ("solution", "solution_set", "general_solution", "free_unknowns",
              "introduced_symbols", "is_finite", "is_complete", "__len__", "__iter__",
              "__getitem__"):
    setattr(Solution, _name, _Answer.__dict__[_name])
Solution._solution = lambda self: self  # type: ignore[attr-defined]
Solution.cases = property(_cases)  # type: ignore[attr-defined]
Solution.definedness = property(_definedness)  # type: ignore[attr-defined]
Expression.solve = _solve  # type: ignore[method-assign]

__all__ = ["Case", "Solution"]
