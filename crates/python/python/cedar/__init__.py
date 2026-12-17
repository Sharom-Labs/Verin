"""Cedar: a computer algebra system.

```python
from cedar import Symbol
x = Symbol("x")
(x / x).print()  # 1  (x ≠ 0)
```
"""

from dataclasses import dataclass

from cedar import _cedar
from cedar._cedar import Expression, Integer, Rational, Symbol
from cedar._operations import EXPRESSION_METHODS
from cedar import errors as _errors
from cedar.errors import *  # noqa: F403


def _mix_in(target: type, mixins: tuple[type, ...]) -> None:
    """Copies the generated methods onto the native class.

    The native class cannot have Python base classes, and native fast paths
    create its instances directly, so the generated mixins are applied by
    copying their attributes. A name defined natively is never replaced.
    """
    for mixin in mixins:
        for name, value in vars(mixin).items():
            if name.startswith("__") or hasattr(target, name):
                continue
            setattr(target, name, value)


_mix_in(Expression, EXPRESSION_METHODS)


@dataclass(frozen=True)
class Decorations:
    """Accents and side scripts on a symbol: part of its identity, never of
    its meaning. ``over=`` and ``under=`` take one mark or a sequence, stacked
    from the symbol outward."""

    over: str | tuple[str, ...] | None = None
    under: str | tuple[str, ...] | None = None
    left_superscript: str | None = None
    left_subscript: str | None = None
    primes: int = 0


__all__ = ["Decorations", "Expression", "Integer", "Rational", "Symbol", *_errors.__all__]
