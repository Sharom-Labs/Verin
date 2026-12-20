"""Units: SI units organised by quantity kind, and flat for compound work.

```python
from verin import Symbol, units
from verin.units.si import km, m, s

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

from verin._verin import Expression
from verin._operations.units import quantity_kind, unit

from verin.units import astronomical, cgs, imperial, nominal, si, us_customary

from ._system import catalogue

_SYSTEMS = {system.__name__.rsplit(".", 1)[-1]: system for system in (si, imperial, us_customary, astronomical, cgs)}


class QuantityKind:
    """A quantity kind: ``set`` is the set of its quantities (the domain of a
    ``quantity=`` symbol), ``difference`` the signed kind, and its units are
    attributes (``units.length.km``)."""

    __slots__ = ("name", "set", "difference", "_units")

    def __init__(self, name: str, unit_names: list[str]) -> None:
        self.name = name
        self.set: Expression = quantity_kind(name)
        self.difference: Expression = quantity_kind(f"{name}.difference")
        self._units = {}
        for qualified in unit_names:
            home, _, member = qualified.rpartition(".")
            # An ambiguous name belongs only to its own system module.
            if member in _AMBIGUOUS:
                continue
            self._units[member] = getattr(_SYSTEMS[home or "si"], member)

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
    for unit_name, kind in catalogue():
        if kind:
            members.setdefault(kind, [])
            if unit_name:
                members[kind].append(unit_name)
    return {kind: QuantityKind(kind, names) for kind, names in members.items()}


_SEEN = set()
_AMBIGUOUS = set()
for _qualified, _ in catalogue():
    _member = _qualified.rsplit(".", 1)[-1]
    if _member in _SEEN:
        _AMBIGUOUS.add(_member)
    _SEEN.add(_member)

_KINDS = _kinds()
globals().update(_KINDS)

__all__ = ["QuantityKind", "unit", "nominal", *_SYSTEMS, *_KINDS]
