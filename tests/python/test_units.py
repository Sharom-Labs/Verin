"""The units binding surface: modules, kinds, quantity=, conversion, text."""

import pytest

from cedar import Expression, InvalidArgument, NameConflict, Symbol, UnknownName, units
from cedar.units.si import Bq, Hz, cycle, kg, km, m, rad, s


def test_conversion_is_exact():
    speed = (36 * km / (3600 * s)).convert_units(m / s)
    assert speed == 10 * m / s
    assert str(speed) == "10 [m/s]"


def test_different_dimensions_do_not_add():
    with pytest.raises(InvalidArgument) as error:
        kg + m
    assert error.value.parameter == "dimension"


def test_kinds_hold_their_units_and_are_sets():
    assert units.mass.kg == kg
    assert units.length.km == km
    with pytest.raises(AttributeError, match="no unit"):
        units.mass.m
    position = Symbol("position_u", quantity=units.length)
    mass = Symbol("mass_u", quantity=units.mass)
    assert (position + 3 * km).convert_units(m) == position + 3000 * m
    with pytest.raises(InvalidArgument):
        mass + position
    with pytest.raises(NameConflict):
        Symbol("mass_u", quantity=units.time)
    change = Symbol("change_u", quantity=units.mass.difference)
    assert change.convert_units(kg) == change


def test_kinds_that_share_a_dimension_stay_apart():
    with pytest.raises(InvalidArgument):
        Hz.convert_units(Bq)
    with pytest.raises(InvalidArgument):
        Hz.convert_units(rad / s)
    omega = (3 * Hz * cycle).convert_units(rad / s)
    assert "π" in str(omega)
    assert (omega / cycle).convert_units(Hz) == 3 * Hz


def test_text_round_trips():
    force = 3 * kg * m / s**2
    assert Expression.parse(str(force)) == force
    assert Expression.parse("3 [kg m/s^2]") == force


def test_unknown_units_suggest():
    with pytest.raises(UnknownName) as error:
        units.unit("Kg")
    assert "kg" in error.value.suggestions
