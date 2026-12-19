//! The entries, append-only (a unit's code is its position). Scales are
//! exact: the SI Brochure, 9th edition (2019), tables 2, 4, and 8; the
//! astronomical unit from IAU 2012 resolution B2; the electronvolt from
//! the exact elementary charge (2019). The dalton is measured, so it has no
//! exact scale.

use super::{Entry, Group, Scale};
use crate::dimension::Dimension;

/// Exponents of length, mass, time, current, temperature, amount, and
/// luminous intensity.
const fn dimension(exponents: [i32; 7]) -> Dimension {
    Dimension::from_integers(exponents)
}

const ONE: Scale = exact(1, 1);

const fn exact(numerator: i128, denominator: i128) -> Scale {
    Scale::Exact {
        numerator,
        denominator,
        pi: 0,
    }
}

const fn times_pi(numerator: i128, denominator: i128) -> Scale {
    Scale::Exact {
        numerator,
        denominator,
        pi: 1,
    }
}

/// A coherent SI unit of a plain group, taking prefixes.
const fn coherent(name: &'static str, exponents: [i32; 7]) -> Entry {
    Entry {
        name,
        dimension: dimension(exponents),
        radians: 0,
        steradians: 0,
        scale: ONE,
        prefixable: true,
        group: Group::Plain,
    }
}

const fn grouped(name: &'static str, exponents: [i32; 7], group: Group) -> Entry {
    Entry {
        group,
        ..coherent(name, exponents)
    }
}

const fn scaled(name: &'static str, exponents: [i32; 7], scale: Scale, prefixable: bool) -> Entry {
    Entry {
        scale,
        prefixable,
        ..coherent(name, exponents)
    }
}

const fn angle(name: &'static str, scale: Scale, prefixable: bool) -> Entry {
    Entry {
        radians: 1,
        scale,
        prefixable,
        ..coherent(name, [0; 7])
    }
}

const fn photometric(name: &'static str, exponents: [i32; 7]) -> Entry {
    Entry {
        steradians: 1,
        ..coherent(name, exponents)
    }
}

const LENGTH: [i32; 7] = [1, 0, 0, 0, 0, 0, 0];
const MASS: [i32; 7] = [0, 1, 0, 0, 0, 0, 0];
const TIME: [i32; 7] = [0, 0, 1, 0, 0, 0, 0];
const TEMPERATURE: [i32; 7] = [0, 0, 0, 0, 1, 0, 0];
const PER_TIME: [i32; 7] = [0, 0, -1, 0, 0, 0, 0];
const ENERGY: [i32; 7] = [2, 1, -2, 0, 0, 0, 0];
const DOSE: [i32; 7] = [2, 0, -2, 0, 0, 0, 0];

pub(crate) static ENTRIES: [Entry; 44] = [
    // Base units (table 2). The kilogram is its own entry; the gram takes
    // every other prefix.
    coherent("m", LENGTH),
    scaled("kg", MASS, ONE, false),
    scaled("g", MASS, exact(1, 1000), true),
    coherent("s", TIME),
    coherent("A", [0, 0, 0, 1, 0, 0, 0]),
    coherent("K", TEMPERATURE),
    coherent("mol", [0, 0, 0, 0, 0, 1, 0]),
    coherent("cd", [0, 0, 0, 0, 0, 0, 1]),
    // Derived units with special names (table 4).
    angle("rad", ONE, true),
    Entry {
        steradians: 1,
        ..coherent("sr", [0; 7])
    },
    grouped("Hz", PER_TIME, Group::Frequency),
    coherent("N", [1, 1, -2, 0, 0, 0, 0]),
    coherent("Pa", [-1, 1, -2, 0, 0, 0, 0]),
    grouped("J", ENERGY, Group::Energy),
    coherent("W", [2, 1, -3, 0, 0, 0, 0]),
    coherent("C", [0, 0, 1, 1, 0, 0, 0]),
    coherent("V", [2, 1, -3, -1, 0, 0, 0]),
    coherent("F", [-2, -1, 4, 2, 0, 0, 0]),
    coherent("ohm", [2, 1, -3, -2, 0, 0, 0]),
    coherent("S", [-2, -1, 3, 2, 0, 0, 0]),
    coherent("Wb", [2, 1, -2, -1, 0, 0, 0]),
    coherent("T", [0, 1, -2, -1, 0, 0, 0]),
    coherent("H", [2, 1, -2, -2, 0, 0, 0]),
    photometric("lm", [0, 0, 0, 0, 0, 0, 1]),
    photometric("lx", [-2, 0, 0, 0, 0, 0, 1]),
    grouped("Bq", PER_TIME, Group::Activity),
    grouped("Gy", DOSE, Group::AbsorbedDose),
    grouped("Sv", DOSE, Group::EquivalentDose),
    coherent("kat", [0, 0, -1, 0, 0, 1, 0]),
    // The degree Celsius: an offset scale of kelvin-sized degrees.
    Entry {
        scale: Scale::Offset {
            numerator: 1,
            denominator: 1,
            offset_numerator: 27315,
            offset_denominator: 100,
        },
        prefixable: false,
        ..coherent("celsius", TEMPERATURE)
    },
    // Units accepted for use with the SI (table 8).
    scaled("min", TIME, exact(60, 1), false),
    scaled("h", TIME, exact(3600, 1), false),
    scaled("d", TIME, exact(86400, 1), false),
    scaled("au", LENGTH, exact(149_597_870_700, 1), false),
    angle("degree", times_pi(1, 180), false),
    angle("arcminute", times_pi(1, 10_800), false),
    angle("arcsecond", times_pi(1, 648_000), true),
    scaled("ha", [2, 0, 0, 0, 0, 0, 0], exact(10_000, 1), false),
    scaled("L", [3, 0, 0, 0, 0, 0, 0], exact(1, 1000), true),
    scaled("t", MASS, exact(1000, 1), true),
    Entry {
        scale: Scale::Measured,
        ..coherent("Da", MASS)
    },
    Entry {
        group: Group::Energy,
        ..scaled(
            "eV",
            ENERGY,
            exact(1_602_176_634, 10_000_000_000_000_000_000_000_000_000),
            true,
        )
    },
    // A plain dimensionless ratio, in `si` by the design.
    scaled("percent", [0; 7], exact(1, 100), false),
    // One full turn, exactly 2π rad (`units.angle.cycle` in the design).
    angle("cycle", times_pi(2, 1), false),
    // New entries go at the end: codes are positions.
];
