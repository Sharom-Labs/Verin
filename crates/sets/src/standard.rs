//! The standard number sets, each a nullary function: `Naturals()` is the
//! set ℕ. As in Lean, `Naturals` contains 0, `Complexes` holds the finite
//! complex numbers, and `ExtendedReals` adds the two infinities (`EReal`).

use verin_kernel::{
    Decorations, DomainFact, FactBits, Facts, FunctionDescriptor, FunctionProperties,
    RegistrationError, RegistryBuilder, StandardDomain,
};

const EXTENDED_COMPLEX: u16 = StandardDomain::EXTENDED_COMPLEXES;
// ExtendedComplexes adds complex infinity, not the two signed infinities.
const EXTENDED_REAL: u16 = StandardDomain::EXTENDED_REALS;
const COMPLEX: u16 = EXTENDED_COMPLEX | StandardDomain::COMPLEXES;
pub(crate) const REAL: u16 = COMPLEX | EXTENDED_REAL | StandardDomain::REALS;
const RATIONAL: u16 = REAL | StandardDomain::RATIONALS;
const INTEGER: u16 = RATIONAL | StandardDomain::INTEGERS;
const NATURAL: u16 = INTEGER | StandardDomain::NATURALS;

const POSITIVE: u32 = FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE;
const NEGATIVE: u32 = FactBits::NEGATIVE | FactBits::NONZERO | FactBits::NONPOSITIVE;

/// Each standard set: its exact name, the number sets every member belongs
/// to, and the sign bits every member has.
const SETS: &[(&str, u16, u32)] = &[
    ("Naturals", NATURAL, FactBits::NONNEGATIVE),
    ("Integers", INTEGER, 0),
    ("Rationals", RATIONAL, 0),
    ("Reals", REAL, 0),
    ("Complexes", COMPLEX, 0),
    ("ExtendedReals", EXTENDED_REAL, 0),
    ("ExtendedComplexes", EXTENDED_COMPLEX, 0),
    ("PositiveReals", REAL, POSITIVE),
    ("NonnegativeReals", REAL, FactBits::NONNEGATIVE),
    ("NegativeReals", REAL, NEGATIVE),
    ("NonpositiveReals", REAL, FactBits::NONPOSITIVE),
];

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    for &(name, _, _) in SETS {
        builder.function(FunctionDescriptor {
            name: name.into(),
            decorations: Decorations::default(),
            arity: Some(0),
            properties: FunctionProperties::default(),
            construct: None,
            facts: None,
        })?;
    }
    Ok(())
}

/// The facts of every member of the standard set called `name`, or `None`
/// if `name` is not a standard set.
pub(crate) fn member_facts(name: &str) -> Option<Facts> {
    let &(_, standard, sign) = SETS.iter().find(|(set, _, _)| *set == name)?;
    Some(Facts {
        domain: DomainFact {
            standard: StandardDomain(standard),
            shape: None,
            custom: None,
        },
        bits: FactBits(FactBits::SCALAR | sign),
        slots: Vec::new(),
    })
}
