//! Compile-time rows for plain named functions with ordinary, eager notation
//! operations. No descriptor, operation record or property map is built at
//! registry creation; only a descriptor actually requested is materialized.

use std::sync::OnceLock;

use crate::{
    ConstructRule, Definedness, FactsRule, FunctionDescriptor, FunctionId, FunctionProperties,
};

use super::index::text_hash;
use super::static_index::StaticIndex;
use super::{
    FunctionEntry, Functions, Implementation, OperationEntry, PropertyValue, RegistrationError,
    functions::entry, names::Names,
};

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
                invocation_prefix: 0,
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
                invocation_prefix: 0,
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

    /// Supplies construction, facts and properties for a head-only row.
    pub const fn with_metadata(mut self, metadata: fn(&str) -> NotationMetadata) -> Self {
        assert!(self.has_head);
        self.metadata = metadata;
        self
    }

    pub(super) fn entry(&self) -> &FunctionEntry {
        self.descriptor.get_or_init(|| {
            let NotationMetadata {
                construct,
                facts,
                properties,
            } = (self.metadata)(self.name);
            let definedness = properties
                .iter()
                .filter(|(_, value)| matches!(value, PropertyValue::Flag(true)))
                .find_map(|(name, _)| Definedness::of_property(name))
                .unwrap_or_default();
            entry(FunctionDescriptor {
                name: self.name.into(),
                decorations: Default::default(),
                arity: self.arity,
                properties: FunctionProperties {
                    definedness,
                    ..FunctionProperties::default()
                },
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
pub struct StaticNotations(pub(super) &'static [StaticNotation]);

impl StaticNotations {
    pub const fn new(rows: &'static [StaticNotation]) -> Self {
        assert!(rows.len() < STATIC_ID as usize);
        Self(rows)
    }
}

/// A frozen collection borrows the name-sorted tables. The high bit marks
/// a static ID; its low bits are the row's ordinal across the tables.
/// None of the tables is walked or copied to prepare this lookup.
#[derive(Default)]
pub(super) struct StaticCatalogues {
    // Keep the standard areas inline even when they register heads and
    // operations separately. Only a custom registry may need to spill.
    tables: [StaticNotations; 8],
    overflow: Vec<StaticNotations>,
    pub(super) index: Option<StaticIndex>,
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

    fn tables(&self) -> impl Iterator<Item = &'static [StaticNotation]> + '_ {
        self.tables
            .iter()
            .take_while(|table| !table.0.is_empty())
            .chain(&self.overflow)
            .map(|table| table.0)
    }

    /// Check runtime-composed registries and audit the fixed engine tables.
    /// A spelling can designate one head and one operation, not two of either.
    pub(super) fn validate(
        &self,
        functions: &Functions,
        operations: &Names,
    ) -> Result<(), RegistrationError> {
        for table in self.tables() {
            for pair in table.windows(2) {
                match pair[0].name.cmp(pair[1].name) {
                    std::cmp::Ordering::Less => {}
                    std::cmp::Ordering::Equal => {
                        return Err(RegistrationError::DuplicateStaticNotations);
                    }
                    std::cmp::Ordering::Greater => {
                        return Err(RegistrationError::UnsortedStaticNotations);
                    }
                }
            }
        }
        for (index, table) in self.tables().enumerate() {
            for row in table {
                let name = row.name;
                let hash = text_hash(name);
                if row.has_head()
                    && functions
                        .find_hashed(hash, name, &crate::Decorations::default())
                        .is_some()
                {
                    return Err(RegistrationError::DuplicateFunction(name.into()));
                }
                if row.operation.is_some() && operations.find_hashed(name, hash).is_some() {
                    return Err(RegistrationError::DuplicateOperation(name.into()));
                }
            }
            for earlier in self.tables().take(index) {
                let mut left = earlier.iter().peekable();
                let mut right = table.iter().peekable();
                while let (Some(a), Some(b)) = (left.peek(), right.peek()) {
                    match a.name.cmp(b.name) {
                        std::cmp::Ordering::Less => {
                            left.next();
                        }
                        std::cmp::Ordering::Greater => {
                            right.next();
                        }
                        std::cmp::Ordering::Equal => {
                            if a.has_head() && b.has_head() {
                                return Err(RegistrationError::DuplicateFunction(a.name.into()));
                            }
                            if a.operation.is_some() && b.operation.is_some() {
                                return Err(RegistrationError::DuplicateOperation(a.name.into()));
                            }
                            left.next();
                            right.next();
                        }
                    }
                }
            }
        }
        Ok(())
    }

    #[inline]
    fn lookup(
        &self,
        name: &str,
        hash: u64,
        matches: impl Fn(&StaticNotation) -> bool,
    ) -> Option<u32> {
        if let Some(index) = self.index {
            return index.lookup(name, hash, matches).map(|row| STATIC_ID + row);
        }
        self.lookup_tables(name, matches)
    }

    #[cold]
    fn lookup_tables(&self, name: &str, matches: impl Fn(&StaticNotation) -> bool) -> Option<u32> {
        let mut base = STATIC_ID;
        for table in self.tables() {
            if let Ok(i) = table.binary_search_by(|row| row.name.cmp(name))
                && matches(&table[i])
            {
                return Some(base + i as u32);
            }
            base += table.len() as u32;
        }
        None
    }

    pub(super) fn head_id(&self, name: &str, hash: u64) -> Option<u32> {
        self.lookup(name, hash, StaticNotation::has_head)
    }

    pub(super) fn operation_id(&self, name: &str, hash: u64) -> Option<u32> {
        self.lookup(name, hash, |row| row.operation.is_some())
    }

    #[inline]
    pub(super) fn get(&self, id: u32) -> Option<&'static StaticNotation> {
        let ordinal = id.checked_sub(STATIC_ID)? as usize;
        if let Some(index) = self.index {
            return index.rows.get(ordinal).copied();
        }
        self.get_from_tables(ordinal)
    }

    #[cold]
    fn get_from_tables(&self, mut index: usize) -> Option<&'static StaticNotation> {
        for table in self.tables() {
            if let Some(row) = table.get(index) {
                return Some(row);
            }
            index -= table.len();
        }
        None
    }

    pub(super) fn len(&self) -> usize {
        self.tables().map(<[_]>::len).sum()
    }

    pub(super) fn rows(&self) -> impl Iterator<Item = &'static StaticNotation> + '_ {
        self.tables().flatten()
    }

    pub(super) fn head_names(&self) -> impl Iterator<Item = &str> {
        self.rows().filter(|row| row.has_head()).map(|row| row.name)
    }

    pub(super) fn head_ids(&self) -> impl Iterator<Item = FunctionId> + '_ {
        (STATIC_ID..)
            .zip(self.rows())
            .filter(|(_, row)| row.has_head())
            .map(|(id, _)| FunctionId(id))
    }

    pub(super) fn operation_names(&self) -> impl Iterator<Item = &str> {
        self.rows()
            .filter(|row| row.operation.is_some())
            .map(|row| row.name)
    }
}
