//! Compile-time rows for plain named functions with ordinary, eager notation
//! operations. No descriptor, operation record or property map is built at
//! registry creation; only a descriptor actually requested is materialized.

use std::sync::OnceLock;

use crate::{ConstructRule, FactsRule, FunctionDescriptor};

use super::{FunctionEntry, Implementation, OperationEntry, PropertyValue, functions::entry};

pub(super) const STATIC_ID: u32 = 1 << 31;

/// Properties of a notation head, independent of any registry's key numbers.
pub struct NotationMetadata {
    pub construct: Option<ConstructRule>,
    pub facts: Option<FactsRule>,
    pub properties: &'static [(&'static str, PropertyValue)],
}

/// One declaration pairing an ordinary operation with its undecorated head.
pub struct StaticNotation {
    pub(super) name: &'static str,
    pub(super) operation: OperationEntry,
    arity: Option<u32>,
    metadata: fn(&str) -> NotationMetadata,
    descriptor: OnceLock<FunctionEntry>,
}

impl StaticNotation {
    pub const fn new(
        name: &'static str,
        arity: u32,
        implementation: Implementation,
        metadata: fn(&str) -> NotationMetadata,
    ) -> Self {
        Self {
            name,
            operation: OperationEntry {
                implementation,
                checkers: (0, 0),
                cacheable: false,
                cache_when: None,
                pending_facts: None,
                structural_prefix: 0,
            },
            arity: Some(arity),
            metadata,
            descriptor: OnceLock::new(),
        }
    }

    /// Let the construction rule validate arity for an overloaded head.
    pub const fn with_variable_arity(mut self) -> Self {
        self.arity = None;
        self
    }

    pub(super) fn entry(&self) -> &FunctionEntry {
        self.descriptor.get_or_init(|| {
            let NotationMetadata {
                construct, facts, ..
            } = (self.metadata)(self.name);
            entry(FunctionDescriptor {
                name: self.name.into(),
                decorations: Default::default(),
                arity: self.arity,
                properties: Default::default(),
                construct,
                facts,
            })
        })
    }

    pub(super) fn properties(&self) -> &'static [(&'static str, PropertyValue)] {
        (self.metadata)(self.name).properties
    }
}

/// A generated, name-sorted table. Its names are validated when the
/// registry freezes, without materializing any descriptors.
#[derive(Clone, Copy, Default)]
pub struct StaticNotations(&'static [StaticNotation]);

impl StaticNotations {
    pub const fn new(rows: &'static [StaticNotation]) -> Self {
        assert!(rows.len() < STATIC_ID as usize);
        Self(rows)
    }

    pub(super) fn lookup(self, name: &str) -> Option<u32> {
        self.0
            .binary_search_by_key(&name, |row| row.name)
            .ok()
            .map(|i| STATIC_ID | i as u32)
    }

    pub(super) fn get(self, id: u32) -> Option<&'static StaticNotation> {
        self.0.get(id.checked_sub(STATIC_ID)? as usize)
    }

    pub(super) fn names(&self) -> impl Iterator<Item = &str> {
        self.0.iter().map(|row| row.name)
    }

    pub(super) fn rows(self) -> &'static [StaticNotation] {
        self.0
    }
}
