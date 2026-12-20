"""Exact solar and planetary conventions from IAU 2015 Resolution B3.

A mass parameter means GM (m³/s²), not a mass in kilograms. These are
conversion constants, not measurements.
"""

from verin._operations.units import nominal as _nominal

solar_radius = _nominal("solar_radius")
solar_irradiance = _nominal("solar_irradiance")
solar_luminosity = _nominal("solar_luminosity")
solar_effective_temperature = _nominal("solar_effective_temperature")
solar_mass_parameter = _nominal("solar_mass_parameter")
earth_equatorial_radius = _nominal("earth_equatorial_radius")
earth_polar_radius = _nominal("earth_polar_radius")
earth_mass_parameter = _nominal("earth_mass_parameter")
jupiter_equatorial_radius = _nominal("jupiter_equatorial_radius")
jupiter_polar_radius = _nominal("jupiter_polar_radius")
jupiter_mass_parameter = _nominal("jupiter_mass_parameter")
