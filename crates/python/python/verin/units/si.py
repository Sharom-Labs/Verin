"""The SI units, every prefix, and the units accepted for use with the SI,
by symbol: ``from verin.units.si import kg, m, s``. The micro prefix is
``μ`` (``μm``); ``ohm``, ``degree``, ``arcminute``, ``arcsecond``,
``celsius``, ``percent``, and ``cycle`` are spelled out."""

from verin._operations.units import unit, unit_catalogue

_NAMES = [name for name, _ in unit_catalogue() if name]
globals().update({name: unit(name) for name in _NAMES})

__all__ = _NAMES
