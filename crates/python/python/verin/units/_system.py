"""Materialize a system namespace from the shared catalogue."""

from functools import cache

from verin._operations.units import unit, unit_catalogue


@cache
def catalogue():
    return tuple(unit_catalogue())


def members(system):
    return {
        member: unit(name)
        for name, _ in catalogue()
        if name
        for home, _, member in [name.rpartition(".")]
        if (home or "si") == system
    }
