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
    pub(super) operation: Option<OperationEntry>,
    /// Whether the name is a function head. An operation alone has none.
    has_head: bool,
    /// `None` lets the construction rule validate the argument count.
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
            operation: Some(OperationEntry {
                implementation,
                checkers: (0, 0),
                cacheable: false,
                cache_when: None,
                pending_facts: None,
                structural_prefix: 0,
            }),
            has_head: true,
            arity: Some(arity),
            metadata,
            descriptor: OnceLock::new(),
        }
    }

    /// A result or notation head with no operation of its own.
    pub const fn head(name: &'static str, arity: u32) -> Self {
        Self {
            name,
            operation: None,
            has_head: true,
            arity: Some(arity),
            metadata: empty_metadata,
            descriptor: OnceLock::new(),
        }
    }

    /// An operation without a notation head. The structural prefix has the
    /// same meaning as in `RegistryBuilder::operation_with_structural_prefix`.
    pub const fn operation(
        name: &'static str,
        implementation: Implementation,
        structural_prefix: u8,
    ) -> Self {
        Self {
            name,
            operation: Some(OperationEntry {
                implementation,
                checkers: (0, 0),
                cacheable: false,
                cache_when: None,
                pending_facts: None,
                structural_prefix,
            }),
            has_head: false,
            arity: None,
            metadata: empty_metadata,
            descriptor: OnceLock::new(),
        }
    }

    pub(super) fn has_head(&self) -> bool {
        self.has_head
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

fn empty_metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: None,
        facts: None,
        properties: &[],
    }
}

/// An immutable name-sorted table. Registry creation validates its names
/// without materializing any descriptors.
#[derive(Clone, Copy, Default)]
pub struct StaticNotations(&'static [StaticNotation]);

impl StaticNotations {
    pub const fn new(rows: &'static [StaticNotation]) -> Self {
        assert!(rows.len() < STATIC_ID as usize);
        Self(rows)
    }
}

/// Most registries carry only a few catalogues. Keep their references inline,
/// not a flattened, heap-allocated copy of every head and operation.
#[derive(Default)]
pub(super) struct StaticCatalogues {
    tables: [StaticNotations; 4],
    overflow: Vec<StaticNotations>,
}

impl StaticCatalogues {
    pub(super) fn add(&mut self, table: StaticNotations) {
        if table.0.is_empty() {
            return;
        }
        if let Some(slot) = self.tables.iter_mut().find(|slot| slot.0.is_empty()) {
            *slot = table;
        } else {
            self.overflow.push(table);
        }
    }

    pub(super) fn tables(&self) -> impl Iterator<Item = &'static [StaticNotation]> + '_ {
        self.tables
            .iter()
            .take_while(|table| !table.0.is_empty())
            .chain(&self.overflow)
            .map(|table| table.0)
    }

    fn lookup(&self, name: &str, matches: impl Fn(&StaticNotation) -> bool) -> Option<u32> {
        let mut offset = STATIC_ID;
        for table in self.tables() {
            if let Ok(index) = table.binary_search_by_key(&name, |row| row.name)
                && matches(&table[index])
            {
                return Some(offset + index as u32);
            }
            offset += table.len() as u32;
        }
        None
    }

    pub(super) fn head_id(&self, name: &str) -> Option<u32> {
        self.lookup(name, StaticNotation::has_head)
    }

    pub(super) fn operation_id(&self, name: &str) -> Option<u32> {
        self.lookup(name, |row| row.operation.is_some())
    }

    pub(super) fn get(&self, id: u32) -> Option<&'static StaticNotation> {
        let mut index = id.checked_sub(STATIC_ID)? as usize;
        for table in self.tables() {
            if let Some(row) = table.get(index) {
                return Some(row);
            }
            index -= table.len();
        }
        None
    }

    pub(super) fn rows(&self) -> impl Iterator<Item = &'static StaticNotation> + '_ {
        self.tables().flatten()
    }

    pub(super) fn len(&self) -> usize {
        self.tables().map(<[_]>::len).sum()
    }

    pub(super) fn head_names(&self) -> impl Iterator<Item = &str> {
        self.rows().filter(|row| row.has_head()).map(|row| row.name)
    }

    pub(super) fn operation_names(&self) -> impl Iterator<Item = &str> {
        self.rows()
            .filter(|row| row.operation.is_some())
            .map(|row| row.name)
    }
}
