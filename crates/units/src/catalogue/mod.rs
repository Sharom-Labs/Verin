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

use cedar_kernel::{Error, ErrorKind};

use crate::dimension::Dimension;

pub(crate) use entries::ENTRIES;
pub(crate) use prefixes::PREFIXES;

/// How a unit's values relate to the coherent SI unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Scale {
    /// `numerator / denominator`, times π when `pi` is set.
    Exact {
        numerator: i128,
        denominator: i128,
        pi: bool,
    },
    /// Known only by measurement (the dalton): no exact conversion exists.
    Measured,
    /// An offset scale (°C): values are built with `.at` or `.difference`.
    Offset { numerator: i128, denominator: i128 },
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
    /// Slot in [`PREFIXES`] plus one; 0 for no prefix.
    pub(crate) prefix_slot: usize,
}

impl Unit {
    pub(crate) fn from_code(code: i64) -> Option<Unit> {
        if code < 0 {
            return None;
        }
        let entry = ENTRIES.get(usize::try_from(code / CODES_PER_ENTRY).ok()?)?;
        let prefix_slot = usize::try_from(code % CODES_PER_ENTRY).ok()?;
        if prefix_slot > PREFIXES.len() || (prefix_slot != 0 && !allows_prefix(entry, prefix_slot))
        {
            return None;
        }
        Some(Unit { entry, prefix_slot })
    }

    pub(crate) fn code(self) -> i64 {
        let index = ENTRIES
            .iter()
            .position(|entry| std::ptr::eq(entry, self.entry))
            .expect("units come from the catalogue");
        index as i64 * CODES_PER_ENTRY + self.prefix_slot as i64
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
    ENTRIES.iter().flat_map(|entry| {
        (0..=PREFIXES.len())
            .filter(move |&slot| slot == 0 || allows_prefix(entry, slot))
            .map(move |prefix_slot| {
                let unit = Unit { entry, prefix_slot };
                (unit.name(), unit)
            })
    })
}

/// The unit with this exact name. The micro sign `µ` is read as the Greek
/// letter `μ`, which is what prints; any other spelling raises with the
/// closest names.
pub(crate) fn lookup(name: &str) -> Result<Unit, Error> {
    let normalized = name.replace('\u{00B5}', "\u{03BC}");
    if let Some(entry) = ENTRIES.iter().find(|entry| entry.name == normalized) {
        return Ok(Unit {
            entry,
            prefix_slot: 0,
        });
    }
    for (slot, (prefix, _)) in PREFIXES.iter().enumerate() {
        if let Some(rest) = normalized.strip_prefix(prefix)
            && let Some(entry) = ENTRIES.iter().find(|entry| entry.name == rest)
            && allows_prefix(entry, slot + 1)
        {
            return Ok(Unit {
                entry,
                prefix_slot: slot + 1,
            });
        }
    }
    Err(unknown_unit(name))
}

/// Whether `name` is a unit (prefixes allowed only where they apply).
fn lookup_exact(name: &str) -> bool {
    ENTRIES.iter().any(|entry| entry.name == name)
        || PREFIXES.iter().enumerate().any(|(slot, (prefix, _))| {
            name.strip_prefix(prefix).is_some_and(|rest| {
                ENTRIES
                    .iter()
                    .any(|entry| entry.name == rest && allows_prefix(entry, slot + 1))
            })
        })
}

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
    // Only names of about the right length are spelled out and compared.
    let length = name.chars().count();
    let candidates = ENTRIES.iter().flat_map(move |entry| {
        std::iter::once("")
            .chain(PREFIXES.iter().map(|(prefix, _)| *prefix))
            .filter(move |prefix| {
                (prefix.chars().count() + entry.name.chars().count()).abs_diff(length) <= 2
            })
            .map(move |prefix| format!("{prefix}{}", entry.name))
    });
    let suggestions =
        crate::suggest::closest(name, candidates.filter(|candidate| lookup_exact(candidate)));
    let hint = match suggestions.as_slice() {
        [] => String::new(),
        names => format!("; did you mean {}?", names.join(", ")),
    };
    Error::new(
        ErrorKind::UnknownName {
            name: name.to_string(),
            suggestions,
        },
        format!("'{name}' is not an SI unit or a unit accepted for use with the SI{hint}"),
    )
}
