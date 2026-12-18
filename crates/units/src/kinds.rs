//! Quantity kinds: named physical quantities with a dimension, the kind a
//! `quantity=` symbol declares. A kind's code is its position (append-only).
//!
//! Only mass, absolute temperature, amount of substance, and luminous
//! intensity default to non-negative values; every other kind defaults to
//! the reals (approved 2026-12-11), since a position or a time is often
//! negative. Kinds that share a dimension (frequency and activity, absorbed
//! and equivalent dose) are told apart by their group.

use cedar_kernel::{Error, ErrorKind};

use crate::catalogue::{Entry, Group};
use crate::dimension::Dimension;

#[derive(Clone, Copy, Debug)]
pub(crate) struct Kind {
    pub(crate) name: &'static str,
    pub(crate) dimension: Dimension,
    pub(crate) radians: i32,
    pub(crate) steradians: i32,
    pub(crate) group: Group,
    pub(crate) nonnegative: bool,
}

const fn kind(name: &'static str, exponents: [i32; 7]) -> Kind {
    Kind {
        name,
        dimension: Dimension::from_integers(exponents),
        radians: 0,
        steradians: 0,
        group: Group::Plain,
        nonnegative: false,
    }
}

const fn nonnegative(name: &'static str, exponents: [i32; 7]) -> Kind {
    Kind {
        nonnegative: true,
        ..kind(name, exponents)
    }
}

const fn grouped(name: &'static str, exponents: [i32; 7], group: Group) -> Kind {
    Kind {
        group,
        ..kind(name, exponents)
    }
}

pub(crate) static KINDS: [Kind; 35] = [
    kind("length", [1, 0, 0, 0, 0, 0, 0]),
    nonnegative("mass", [0, 1, 0, 0, 0, 0, 0]),
    kind("time", [0, 0, 1, 0, 0, 0, 0]),
    kind("electric_current", [0, 0, 0, 1, 0, 0, 0]),
    nonnegative("temperature", [0, 0, 0, 0, 1, 0, 0]),
    nonnegative("amount_of_substance", [0, 0, 0, 0, 0, 1, 0]),
    nonnegative("luminous_intensity", [0, 0, 0, 0, 0, 0, 1]),
    Kind {
        radians: 1,
        ..kind("angle", [0; 7])
    },
    Kind {
        steradians: 1,
        ..kind("solid_angle", [0; 7])
    },
    grouped("frequency", [0, 0, -1, 0, 0, 0, 0], Group::Frequency),
    kind("force", [1, 1, -2, 0, 0, 0, 0]),
    kind("pressure", [-1, 1, -2, 0, 0, 0, 0]),
    grouped("energy", [2, 1, -2, 0, 0, 0, 0], Group::Energy),
    kind("power", [2, 1, -3, 0, 0, 0, 0]),
    kind("electric_charge", [0, 0, 1, 1, 0, 0, 0]),
    kind("electric_potential", [2, 1, -3, -1, 0, 0, 0]),
    kind("capacitance", [-2, -1, 4, 2, 0, 0, 0]),
    kind("resistance", [2, 1, -3, -2, 0, 0, 0]),
    kind("conductance", [-2, -1, 3, 2, 0, 0, 0]),
    kind("magnetic_flux", [2, 1, -2, -1, 0, 0, 0]),
    kind("magnetic_flux_density", [0, 1, -2, -1, 0, 0, 0]),
    kind("inductance", [2, 1, -2, -2, 0, 0, 0]),
    Kind {
        steradians: 1,
        ..kind("luminous_flux", [0, 0, 0, 0, 0, 0, 1])
    },
    Kind {
        steradians: 1,
        ..kind("illuminance", [-2, 0, 0, 0, 0, 0, 1])
    },
    grouped("activity", [0, 0, -1, 0, 0, 0, 0], Group::Activity),
    grouped("absorbed_dose", [2, 0, -2, 0, 0, 0, 0], Group::AbsorbedDose),
    grouped(
        "equivalent_dose",
        [2, 0, -2, 0, 0, 0, 0],
        Group::EquivalentDose,
    ),
    kind("catalytic_activity", [0, 0, -1, 0, 0, 1, 0]),
    kind("area", [2, 0, 0, 0, 0, 0, 0]),
    kind("volume", [3, 0, 0, 0, 0, 0, 0]),
    kind("velocity", [1, 0, -1, 0, 0, 0, 0]),
    kind("acceleration", [1, 0, -2, 0, 0, 0, 0]),
    grouped("torque", [2, 1, -2, 0, 0, 0, 0], Group::Torque),
    Kind {
        radians: 1,
        ..kind("angular_frequency", [0, 0, -1, 0, 0, 0, 0])
    },
    grouped(
        "temperature.difference",
        [0, 0, 0, 0, 1, 0, 0],
        Group::TemperatureDifference,
    ),
];

pub(crate) fn from_code(code: i64) -> Option<&'static Kind> {
    KINDS.get(usize::try_from(code).ok()?)
}

pub(crate) fn code(kind: &Kind) -> i64 {
    KINDS
        .iter()
        .position(|candidate| std::ptr::eq(candidate, kind))
        .expect("kinds come from the table") as i64
}

pub(crate) fn lookup(name: &str) -> Result<&'static Kind, Error> {
    KINDS.iter().find(|kind| kind.name == name).ok_or_else(|| {
        let suggestions = crate::suggest::closest(
            name,
            KINDS.iter().map(|kind| (kind.name, std::iter::once(""))),
        );
        let hint = match suggestions.as_slice() {
            [] => String::new(),
            names => format!("; did you mean {}?", names.join(", ")),
        };
        Error::new(
            ErrorKind::UnknownName {
                name: name.to_string(),
                suggestions,
            },
            format!("'{name}' is not a quantity kind{hint}"),
        )
    })
}

/// The kind whose namespace lists this unit: the one with its dimension,
/// angle powers, and group. `None` for a plain ratio (`percent`) and for
/// offset scales, which belong to temperature by name.
pub(crate) fn of_entry(entry: &Entry) -> Option<&'static Kind> {
    if entry.name == "celsius" {
        return KINDS.iter().find(|kind| kind.name == "temperature");
    }
    KINDS.iter().find(|kind| {
        kind.dimension == entry.dimension
            && kind.radians == entry.radians
            && kind.steradians == entry.steradians
            && kind.group == entry.group
            && !(entry.dimension.is_dimensionless() && entry.radians == 0 && entry.steradians == 0)
    })
}
