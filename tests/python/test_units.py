"""The units binding surface: modules, kinds, quantity=, conversion, text."""

import pytest

from verin import Expression, InvalidArgument, NameConflict, Rational, Symbol, UnknownName, units
from verin.units.si import Bq, Hz, cycle, kg, km, m, rad, s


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
    converted = (position + 3 * km).convert_units(m)
    assert converted.expand() == position + 3000 * m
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


@pytest.mark.parametrize(
    "value, expected",
    [
        (36 * km / (3600 * s), 10 * m / s),
        (3 * units.activity.kBq, 3000 * Bq),
        (3 * units.frequency.kHz, 3000 * Hz),
        (2 * units.si.kGy, 2000 * units.si.Gy),
        (2 * units.si.mSv, units.si.Sv / 500),
        (2 * units.si.percent, Rational(1, 50)),
    ],
)
def test_system_target_keeps_coherent_kinds(value, expected):
    assert value.convert_units(units.si) == expected


def test_celsius_is_an_exact_display_view_of_kelvin():
    celsius, kelvin = units.temperature.celsius, units.temperature.K
    assert celsius is units.si.celsius
    temperature = celsius.at(20)
    assert temperature == Rational(5863, 20) * kelvin
    display = (2 * temperature).convert_units(celsius)
    assert str(display) == "313.15 °C"
    assert display.convert_units(kelvin) == Rational(5863, 10) * kelvin
    assert 2 * display == 4 * temperature
    assert display + kelvin == 2 * temperature + kelvin
    assert eval(display.to_text("code"), {"units": units}) == display
    with pytest.raises(InvalidArgument, match="offset scale"):
        20 * celsius
    with pytest.raises(InvalidArgument):
        celsius.difference(5 * m)


def test_temperature_differences_do_not_pick_up_an_affine_offset():
    from verin import Integer

    celsius, kelvin = units.temperature.celsius, units.temperature.K
    change = celsius.difference(5)
    for difference in (change, celsius.at(20) - celsius.at(15)):
        assert (difference / kelvin).convert_units(units.si) == Integer(5)
        with pytest.raises(InvalidArgument, match="difference"):
            difference.convert_units(celsius)


def test_ambiguous_work_can_be_declared_torque_but_not_relabelled():
    joule, newton = units.energy.J, units.force.N
    work = newton * m
    assert work.convert_units(joule) == joule
    torque = work.as_kind(units.torque)
    assert torque.convert_units(units.si) == torque
    assert eval(torque.to_text("code"), {"units": units}) == torque
    with pytest.raises(InvalidArgument, match="different kinds"):
        joule + torque
    with pytest.raises(InvalidArgument, match="different kinds"):
        torque.convert_units(joule)
    with pytest.raises(InvalidArgument, match="different kinds"):
        joule.as_kind(units.torque)
    with pytest.raises(InvalidArgument, match="different dimensions"):
        newton.as_kind(units.torque)


def test_calculus_carries_the_dimension_of_the_variable():
    time = Symbol("time_u", quantity=units.time)
    speed = 3 * m / s
    position = speed * time
    assert position.derivative(time) == speed
    assert speed.integrate(time).derivative(time) == speed
    assert (1 / time).integrate(time).is_complete()


def test_solve_retains_solution_units_and_filters_by_quantity_domain():
    position = Symbol("position_solve_u", quantity=units.length)
    time = Symbol("time_solve_u", quantity=units.time)
    mass = Symbol("mass_solve_u", quantity=units.mass)
    speed = position / time
    equations = speed.equal_to(3 * m / s) & time.equal_to(2 * s)
    assert equations.solve(position, time).solution == {position: 6 * m, time: 2 * s}
    assert list(mass.equal_to(-kg).solve(mass)) == []
    with pytest.raises(InvalidArgument, match="different dimensions"):
        position.equal_to(time).solve(position)


def test_system_names_distinguish_gallons_and_round_trip():
    from verin.units.imperial import gallon as british
    from verin.units.us_customary import gallon as american
    from verin.units.si import L

    assert british.convert_units(L) == Rational(454609, 100000) * L
    assert american.convert_units(L) == Rational(3785411784, 1000000000) * L
    assert not hasattr(units.volume, "gallon")
    for gallon in (british, american):
        quantity = 3 * gallon
        assert Expression.parse(str(quantity)) == quantity
        assert eval(repr(quantity), {"units": units}) == quantity
        assert quantity.convert_units(L).convert_units(gallon) == quantity


def test_fahrenheit_uses_the_absolute_offset_only_for_readings():
    from verin.units.us_customary import fahrenheit, rankine
    from verin.units.si import K

    freezing = Rational(27315, 100) * K
    assert fahrenheit.at(32) == freezing
    assert (Rational(49167, 100) * rankine).convert_units(K) == freezing
    assert fahrenheit.difference(18) == units.temperature.celsius.difference(10)
    display = freezing.convert_units(units.us_customary)
    assert str(display) == "32 °F"
    assert eval(repr(display), {"units": units, "Rational": Rational}) == display


@pytest.mark.parametrize(("name", "magnitude", "unit"), [
    ("solar_radius", 695700000, "m"),
    ("solar_irradiance", 1361, "kg/s^3"),
    ("solar_luminosity", 382800000000000000000000000, "kg*m^2/s^3"),
    ("solar_effective_temperature", 5772, "K"),
    ("solar_mass_parameter", 132712440000000000000, "m^3/s^2"),
    ("earth_equatorial_radius", 6378100, "m"),
    ("earth_polar_radius", 6356800, "m"),
    ("earth_mass_parameter", 398600400000000, "m^3/s^2"),
    ("jupiter_equatorial_radius", 71492000, "m"),
    ("jupiter_polar_radius", 66854000, "m"),
    ("jupiter_mass_parameter", 126686530000000000, "m^3/s^2"),
])
def test_iau_nominal_quantities_are_exact_coherent_si(name, magnitude, unit):
    value = getattr(units.nominal, name)
    assert value == Expression.parse(f"{magnitude}[{unit}]")
