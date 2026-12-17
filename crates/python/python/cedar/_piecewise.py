"""Piecewise values: ordered branches, each a value and the condition that
chooses it, tried in order, and an optional ``otherwise`` value.

```python
from cedar import Piecewise, Symbol
x = Symbol("x")
Piecewise((1, x.not_equal_to(0)), otherwise=0)
```
"""

from cedar import _cedar
from cedar._cedar import Condition, Expression


def Piecewise(
    *branches: "tuple[Expression | int, Condition]",
    otherwise: "Expression | int | None" = None,
) -> Expression:
    """The value of the first branch whose condition holds, or ``otherwise``
    where none does. Without ``otherwise`` the value is undefined where no
    condition holds. Guards on a branch's value stay on that branch."""
    arguments: list[object] = []
    for branch in branches:
        if not isinstance(branch, tuple) or len(branch) != 2:
            raise TypeError(
                "each branch of Piecewise is a (value, condition) pair, such as "
                "(1, x.not_equal_to(0)); the value for every other input is otherwise=..."
            )
        value, condition = branch
        if isinstance(condition, bool):
            raise TypeError(
                "a branch's condition must be a Condition, not a Python bool (a mistaken "
                "== instead of .equal_to(...)?); for the value everywhere else, use otherwise=..."
            )
        if not isinstance(condition, Condition):
            raise TypeError(
                f"a branch's condition must be a Condition, not {type(condition).__name__}"
            )
        arguments += [value, condition]
    if otherwise is not None:
        arguments += [otherwise, Condition.true]
    return _cedar.construct("piecewise", *arguments)


__all__ = ["Piecewise"]
