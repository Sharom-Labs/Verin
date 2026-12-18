"""The SI units, every prefix, and the units accepted for use with the SI,
by symbol: ``from verin.units.si import kg, m, s``. The micro prefix is
``μ`` (``μm``); ``ohm``, ``degree``, ``arcminute``, ``arcsecond``,
``celsius``, ``percent``, and ``cycle`` are spelled out."""

from ._system import members

_units = members("si")
globals().update(_units)
__all__ = list(_units)
