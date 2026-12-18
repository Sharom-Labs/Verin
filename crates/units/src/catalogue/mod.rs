//! The SI catalogue: base and derived units (SI Brochure, 9th edition,
//! tables 2 and 4), the 24 prefixes (including the 2022 additions), and the
//! units accepted for use with the SI (table 8), each with its exact scale
//! to the coherent SI unit of its dimension.
//!
//! A unit is identified by a code: its entry's position times 32 plus its
//! prefix's slot (0 for none). Entries are append-only, so codes stay stable
//! in saved work.

mod entries;
mod prefixes;
mod systems;

use systems::SYSTEM_ENTRIES;

use verin_kernel::{Error, ErrorKind};

use crate::dimension::Dimension;

pub(crate) use entries::ENTRIES;
pub(crate) use prefixes::PREFIXES;

/// How a unit's values relate to the coherent SI unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Scale {
    /// `numerator / denominator`, times π raised to `pi`.
    Exact {
        numerator: i128,
        denominator: i128,
        pi: i8,
    },
    /// Known only by measurement (the dalton): no exact conversion exists.
    Measured,
    /// An offset scale (°C): values are built with `.at` or `.difference`.
    Offset {
        numerator: i128,
        denominator: i128,
        offset_numerator: i128,
        offset_denominator: i128,
    },
}

/// Distinctions a dimension alone misses: Hz and Bq are both 1/s, Gy and Sv
/// are both J/kg. Units of different groups never convert into each other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Group {
    Plain,
    Frequency,
    Activity,
    AbsorbedDose,
    EquivalentDose,
    Energy,
    Torque,
    TemperatureDifference,
}

/// One catalogue entry.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Entry {
    /// The unit symbol, as printed and parsed, and the Python name.
    pub(crate) name: &'static str,
    pub(crate) dimension: Dimension,
    /// Powers of the radian and the steradian in the unit (the degree is
    /// an angle, the lumen is cd·sr): kept apart from the dimension, so
    /// angles stay their own kind although their dimension is 1.
    pub(crate) radians: i32,
    pub(crate) steradians: i32,
    pub(crate) scale: Scale,
    /// Whether SI prefixes apply.
    pub(crate) prefixable: bool,
    pub(crate) group: Group,
}

/// Codes per entry: room for the 24 prefixes and "none".
pub(crate) const CODES_PER_ENTRY: i64 = 32;

/// A unit: its entry and its prefix (as a power of ten).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Unit {
    pub(crate) entry: &'static Entry,
    index: usize,
    /// Slot in [`PREFIXES`] plus one; 0 for no prefix.
    pub(crate) prefix_slot: usize,
}

impl Unit {
    pub(crate) fn from_code(code: i64) -> Option<Unit> {
        if code < 0 {
            return None;
        }
        let index = usize::try_from(code / CODES_PER_ENTRY).ok()?;
        let entry = if let Some(entry) = ENTRIES.get(index) {
            entry
        } else {
            SYSTEM_ENTRIES.get(index - ENTRIES.len())?
        };
        let prefix_slot = usize::try_from(code % CODES_PER_ENTRY).ok()?;
        if prefix_slot > PREFIXES.len() || (prefix_slot != 0 && !allows_prefix(entry, prefix_slot))
        {
            return None;
        }
        Some(Unit {
            entry,
            index,
            prefix_slot,
        })
    }

    pub(crate) fn code(self) -> i64 {
        self.index as i64 * CODES_PER_ENTRY + self.prefix_slot as i64
    }

    /// The power of ten the prefix contributes.
    pub(crate) fn prefix_exponent(self) -> i32 {
        match self.prefix_slot {
            0 => 0,
            slot => PREFIXES[slot - 1].1,
        }
    }

    /// The printed name: prefix symbol, then the entry's symbol.
    pub(crate) fn name(self) -> String {
        match self.prefix_slot {
            0 => self.entry.name.to_string(),
            slot => format!("{}{}", PREFIXES[slot - 1].0, self.entry.name),
        }
    }
}

/// The gram takes every prefix but kilo: the kilogram is its own entry.
fn allows_prefix(entry: &Entry, slot: usize) -> bool {
    entry.prefixable && !(entry.name == "g" && PREFIXES[slot - 1].0 == "k")
}

/// Every unit name: each entry, then each prefixed form, in code order.
pub(crate) fn names() -> impl Iterator<Item = (String, Unit)> {
    ENTRIES
        .iter()
        .chain(SYSTEM_ENTRIES.iter())
        .enumerate()
        .flat_map(|(index, entry)| {
            (0..=PREFIXES.len())
                .filter(move |&slot| slot == 0 || allows_prefix(entry, slot))
                .map(move |prefix_slot| {
                    let unit = Unit {
                        entry,
                        index,
                        prefix_slot,
                    };
                    (unit.name(), unit)
                })
        })
}

/// The unit with this exact name. Additional systems use their qualified
/// name, so a US gallon can never be mistaken for an imperial gallon.
pub(crate) fn lookup(name: &str) -> Result<Unit, Error> {
    if name.as_bytes().contains(&b'.') {
        return lookup_qualified(name);
    }
    let normalized;
    let name = if name.starts_with('µ') {
        normalized = name.replacen('µ', "μ", 1);
        normalized.as_str()
    } else {
        name
    };
    let find = |name: &str| {
        let index = ENTRIES.iter().position(|entry| entry.name == name)?;
        Some((index, &ENTRIES[index]))
    };
    if let Some((index, entry)) = find(name) {
        return Ok(Unit {
            entry,
            index,
            prefix_slot: 0,
        });
    }
    for (slot, (prefix, _)) in PREFIXES.iter().enumerate() {
        if let Some(rest) = name.strip_prefix(prefix)
            && let Some((index, entry)) = find(rest)
            && allows_prefix(entry, slot + 1)
        {
            return Ok(Unit {
                entry,
                index,
                prefix_slot: slot + 1,
            });
        }
    }
    Err(unknown_unit(name))
}

#[cold]
fn lookup_qualified(name: &str) -> Result<Unit, Error> {
    let Some(index) = SYSTEM_ENTRIES.iter().position(|entry| entry.name == name) else {
        return Err(unknown_unit(name));
    };
    Ok(Unit {
        entry: &SYSTEM_ENTRIES[index],
        index: ENTRIES.len() + index,
        prefix_slot: 0,
    })
}

#[cold]
fn unknown_unit(name: &str) -> Error {
    if matches!(name, "Np" | "B" | "dB") {
        return Error::new(
            ErrorKind::InvalidArgument {
                parameter: "name".into(),
            },
            format!(
                "'{name}' is a logarithmic unit: levels and gains are not ordinary factors and are not available yet"
            ),
        );
    }
    // Each stem with the prefixes it takes, so every candidate is a unit.
    let qualified = name.as_bytes().contains(&b'.');
    let entries = if qualified {
        SYSTEM_ENTRIES.as_slice()
    } else {
        &ENTRIES
    };
    let stems = entries.iter().map(|entry| {
        let prefixes = std::iter::once("").chain(
            PREFIXES
                .iter()
                .enumerate()
                .filter(move |&(slot, _)| allows_prefix(entry, slot + 1))
                .map(|(_, (prefix, _))| *prefix),
        );
        (entry.name, prefixes)
    });
    let suggestions = crate::suggest::closest(name, stems);
    let hint = match suggestions.as_slice() {
        [] => String::new(),
        names => format!("; did you mean {}?", names.join(", ")),
    };
    Error::new(
        ErrorKind::UnknownName {
            name: name.to_string(),
            suggestions,
        },
        if qualified {
            format!("'{name}' is not a catalogue unit{hint}")
        } else {
            format!("'{name}' is not an SI unit or a unit accepted for use with the SI{hint}")
        },
    )
}
