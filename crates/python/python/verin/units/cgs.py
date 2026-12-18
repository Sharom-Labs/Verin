"""Mechanical CGS units."""

from ._system import members

_units = members("cgs")
globals().update(_units)
__all__ = list(_units)
