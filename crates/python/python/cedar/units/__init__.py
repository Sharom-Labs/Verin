"""Units: SI units organised by quantity kind, and flat for compound work.

```python
from cedar import Symbol, units
from cedar.units.si import km, m, s

speed = (36 * km / (3600 * s)).convert_units(m / s)  # 10 [m/s]
position = Symbol("position", quantity=units.length)
mass = Symbol("m", quantity=units.mass)              # non-negative
units.mass.kg                                        # the kilogram
```

A kind (``units.mass``) is the set of quantities of that kind; its units are
attributes, and ``.difference`` is its signed partner. Units are the same
objects in ``units.<kind>`` and ``units.si``. Like the standard sets, units
contain no symbols, so they mean the same in every workspace.
"""

from cedar._cedar import Expression
from cedar._operations.units import quantity_kind, unit, unit_catalogue

from cedar.units import si


class QuantityKind:
    """A quantity kind: ``set`` is the set of its quantities (the domain of a
    ``quantity=`` symbol), ``difference`` the signed kind, and its units are
    attributes (``units.length.km``)."""

    __slots__ = ("name", "set", "difference", "_units")

    def __init__(self, name: str, unit_names: list[str]) -> None:
        self.name = name
        self.set: Expression = quantity_kind(name)
        self.difference: Expression = quantity_kind(f"{name}.difference")
        self._units = {unit_name: getattr(si, unit_name) for unit_name in unit_names}

    def __getattr__(self, attribute: str) -> Expression:
        try:
            return self._units[attribute]
        except KeyError:
            raise AttributeError(
                f"units.{self.name} has no unit {attribute!r}; it has {', '.join(self._units)}"
            ) from None

    def __dir__(self) -> list[str]:
        return [*self._units, "name", "set", "difference"]

    def __repr__(self) -> str:
        return f"units.{self.name}"


def _kinds() -> dict[str, QuantityKind]:
    members: dict[str, list[str]] = {}
    for unit_name, kind in unit_catalogue():
        if kind:
            members.setdefault(kind, [])
            if unit_name:
                members[kind].append(unit_name)
    return {kind: QuantityKind(kind, names) for kind, names in members.items()}


_KINDS = _kinds()
globals().update(_KINDS)

__all__ = ["QuantityKind", "si", "unit", *_KINDS]
